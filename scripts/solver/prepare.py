"""Stage the standalone positive-slope proof from two pinned upstream sources.

Run in the release checkout. This script never invokes an upstream Lake file.
The output directory must be new. The two Git revisions are fixed below.
"""
import argparse
import hashlib
import io
import json
from pathlib import Path
import re
import subprocess
import tarfile
import tempfile


HERE = Path(__file__).resolve().parent
PCF = HERE.parents[1]
MAKH = "fcbe2e3cb1556454cc6346fcf4466dfc6b2ba100"
TAU = "8da081f38942c3b2b4930ac863f772106d6ef9d8"
TAU_SHA = "c50a3e9125be68b1faaae36a6f57d49b795efa6db960b22288a7f7db264c8574"
IMPORT = re.compile(r"^(?:(?:public|private|meta) )*import +(?:all )?([\w.]+)", re.M)


def read_archive(archive, root, prefix, allowed):
    """Copy regular Lean files only. No links or archive permissions are used."""
    for entry in archive:
        if not entry.isfile() or not entry.name.startswith(prefix):
            continue
        name = entry.name[len(prefix):]
        if not name.startswith(allowed) or not name.endswith(".lean"):
            continue
        if ".." in Path(name).parts or Path(name).is_absolute():
            raise ValueError(name)
        dest = root / name
        dest.parent.mkdir(exist_ok=True, parents=True)
        dest.write_bytes(archive.extractfile(entry).read())


def stage_sources(source, dest):
    # Just one version of TauCeti, with the exact modules required to prove
    # the equation and reconstruct the real metric. No flow dependency.
    pending = ["DiniEndpoint.ABAUXSolve", "Kahler.ModelMetric"]
    dependencies = {}
    mathlib = set()
    while pending:
        name = pending.pop()
        if name.startswith("Mathlib."):
            mathlib.add(name)
            continue
        if name in dependencies:
            continue
        rel = Path(name.replace(".", "/") + ".lean")
        origin = PCF if name.startswith("Kahler.") else source
        text = (origin / rel).read_text(encoding="utf-8")
        dependencies[name] = IMPORT.findall(text)
        pending.extend(dependencies[name])
        (dest / rel).parent.mkdir(exist_ok=True, parents=True)
        (dest / rel).write_text(text, encoding="utf-8")
    return dependencies, mathlib


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("makh", type=Path, help="local Git repository for AlmostHermitianMA-Lean")
    p.add_argument("tau", type=Path, help="pinned GitHub tar.gz archive of TauCeti")
    p.add_argument("dest", type=Path, help="new output directory")
    args = p.parse_args()
    if hashlib.sha256(args.tau.read_bytes()).hexdigest() != TAU_SHA:
        p.error("TauCeti archive checksum mismatch")
    pin = json.loads((PCF / "lake-manifest.json").read_text())
    mathlib_pin = next(x["rev"] for x in pin["packages"] if x["name"] == "mathlib")
    git = ["git", "-C", str(args.makh.resolve())]
    raw = subprocess.check_output(git + ["archive", MAKH, "MAKH", "DiniEndpoint"])
    dest = args.dest.resolve()
    dest.mkdir(parents=True, exist_ok=False)
    with tempfile.TemporaryDirectory() as work:
        source = Path(work)
        with tarfile.open(fileobj=io.BytesIO(raw)) as archive:
            read_archive(archive, source, "", ("MAKH/", "DiniEndpoint/"))
        with tarfile.open(args.tau, mode="r|gz") as archive:
            read_archive(archive, source, f"TauCeti-{TAU}/", ("TauCeti/",))
        subprocess.run(["git", "apply", "--unidiff-zero", str(HERE / "solver.patch")],
                       cwd=source, check=True)
        dependencies, mathlib = stage_sources(source, dest)
    (dest / "lean-toolchain").write_bytes((PCF / "lean-toolchain").read_bytes())
    config = (HERE / "project.toml.in").read_text().replace("MATHLIB_PIN", mathlib_pin)
    (dest / "lakefile.toml").write_text(config)
    bridge = (HERE.parent / "compat/RealWedge.lean").read_text()
    if bridge.count("import LogVolumeExcerpt") != 1:
        raise ValueError("Review the import list in RealWedge.lean")
    bridge = bridge.replace("import LogVolumeExcerpt", "import DiniEndpoint.ABAUXSolve")
    # This build imports the actual proof module. Drop the lightweight
    # test's header, which describes definition extraction only.
    bridge = bridge[:bridge.index("/-!")] + bridge[bridge.index("namespace Kahler.Compat"):]
    (dest / "RealWedge.lean").write_text(bridge)
    (dest / "ApplySolver.lean").write_bytes((HERE / "ApplySolver.lean").read_bytes())
    (dest / "mathlib.txt").write_text("\n".join(sorted(mathlib)) + "\n")
    pins = dict(MAKH=MAKH, TauCeti=TAU, mathlib=mathlib_pin, imports=dependencies)
    (dest / "sources.json").write_text(json.dumps(pins, indent=2) + "\n")
    (dest / "LICENSE-TauCeti").write_bytes(
        subprocess.check_output(git + ["show", MAKH + ":vendor/LICENSE"]))
    print(f"Staged {len(dependencies)} dependency modules in {dest}")


if __name__ == "__main__":
    main()
