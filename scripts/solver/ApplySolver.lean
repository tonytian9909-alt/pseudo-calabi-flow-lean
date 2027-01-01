import Lean.Util.CollectAxioms
import DiniEndpoint.ABAUXSolve
import RealWedge

/-! # Discharge the positive-slope premise with the upstream proof

This target belongs to the separate single-TauCeti build. Neither
`LogVolumeExcerpt` nor an axiom about the auxiliary equation is imported.
-/
open Kahler
open scoped Manifold ContDiff

namespace Kahler.Compat

theorem auxiliarySolver (n : ℕ) (M : Type*) :
    AuxiliarySolver n (EuclideanSpace ℂ (Fin n)) M := by
  intro metric charts mf bundle compact connected regular riemannian
    J Ω hd hn hJ hw hg s hs F hF
  exact MAKH.AB.Auxiliary.solve hd hn hJ hw hg hs hF

theorem yauEquation {n : ℕ} {κ M : Type*} [TopologicalSpace M]
    {a : ComplexCover (Fin n) κ M} (G : a.Form) :
    G.YauEquation :=
  yauEquation_of_solver G (auxiliarySolver n M)

end Kahler.Compat

open Lean in
run_cmd do
  for name in #[`MAKH.AB.Auxiliary.solve, `Kahler.Compat.yauEquation] do
    for ax in ← collectAxioms name do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "{name} depends on {ax}"

#print axioms MAKH.AB.Auxiliary.solve
#print axioms Kahler.Compat.yauEquation
