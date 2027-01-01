module

public import Kahler.KahlerLaplacian
public import Kahler.RiemannianVolume
import Mathlib.Tactic.Positivity

/-! # Laplace–Beltrami of the tangent metric on a complex cover

Each chart uses its pulled-back real bilinear form and its real Gram
density. Computing in any chart recovers twice the complex trace.
No hypothesis about the flow, measure or compactness is needed.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open MatrixCalculus ComplexCoordinates Filter
open scoped Topology ComplexOrder Matrix.Norms.Operator

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} (k : a.Potential)
  {i : κ} {y : ι → ℂ} {f : M → ℝ}

def laplaceBeltrami (f : M → ℝ) (x : M) : ℝ :=
  coordinateLaplacian (k.pullbackMetric (a.index x)) (k.realDensity (a.index x))
    (f ∘ a.e (a.index x)) (a.point x)

/-- The coordinate formula needs regularity only at this point. -/
theorem coordinateLaplacian_eq (hi : y ∈ (a.e i).source)
    (hf : ContDiffAt ℝ 2 (f ∘ a.e i) y) :
    coordinateLaplacian (k.pullbackMetric i) (k.realDensity i) (f ∘ a.e i) y =
    2 * (k.chartLap f i y).re := by
  have mem := (a.e i).open_source.eventually_mem hi
  have hb : k.pullbackMetric i =ᶠ[𝓝 y] fun z => realMetricForm (k.metric i z) :=
    mem.mono fun _ hz => k.pullbackMetric_eq hz
  have hr : k.realDensity i =ᶠ[𝓝 y] fun z => 2 ^ Fintype.card ι * k.density i z :=
    mem.mono fun _ hz => k.realDensity_eq hz
  rw [coordinateLaplacian_congr _ _ _ hb hr EventuallyEq.rfl]
  exact coordinateLaplacian_hessian (u := k.localPotential i)
    ((k.smooth_at hi).of_le (by norm_num)) (mem.mono fun z hz => k.positive i z hz)
    hf (pow_pos zero_lt_two _)

theorem laplaceBeltrami_eq (hf : a.Twice f) (x : M) :
    k.laplaceBeltrami f x = 2 * k.laplacian f x :=
  k.coordinateLaplacian_eq (a.point_mem x)
    ((hf _).contDiffAt ((a.e _).open_source.mem_nhds (a.point_mem x)))

theorem laplaceBeltrami_chart (hf : a.Twice f) (hi : y ∈ (a.e i).source) :
    k.laplaceBeltrami f (a.e i y) =
      coordinateLaplacian (k.pullbackMetric i) (k.realDensity i) (f ∘ a.e i) y := by
  rw [k.laplaceBeltrami_eq hf, k.laplacian_chart hf hi,
    k.coordinateLaplacian_eq hi ((hf _).contDiffAt ((a.e _).open_source.mem_nhds hi))]

end Kahler.ComplexCover.Potential
