module

public import Kahler.CoordinatePullback
public import Kahler.ComplexHessianMap
public import Kahler.LinearizedPotential

/-! # Reading the full two-jet in arbitrary charts

The parameter is the strong coordinate. Only the spatial derivatives
are taken. Each field varies continuously in the local little Hölder norm.
-/
@[expose] public section
namespace Kahler.ComplexCover.Coordinates
open Little Filter ComplexHessian
open scoped Matrix.Norms.Operator Topology

variable {I κ X E F : Type*} [Fintype I] [Fintype κ] [MetricSpace X] [CompactSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {a : ComplexCover I κ X} {ι : E →L[ℝ] F} {r : Realization X F}
  (c : Coordinates a ι r) {i : κ} {z : I → ℂ}

include c

theorem chartJet (u : E) (hz : z ∈ (a.e i).source) :
    JetFamilyAt r.β (fun v y => r.ev (a.e i y) (ι v)) u z := by
  have sm : a.SmoothAction (fun _ : E => id) := fun b _ _ p hi hj =>
    (tr_smooth hi hj).comp (f := Prod.snd) (b,p) contDiffAt_snd
  exact (c.pieces.pull_jet r.pos r.lt continuous_snd sm c.equiv.continuous i u z hz).congr
    (Eventually.of_forall fun p => (c.ev p.1 (a.e i p.2)).symm)

theorem chartHessian [DecidableEq I] (u : E) (hz : z ∈ (a.e i).source) :
    FamilyAt r.β (fun v => a.hessian (fun x => r.ev x (ι v)) i) u z := by
  have h := c.chartJet u hz
  exact (h.second.map fromRealSecond).congr
    (h.regular.mono fun _ reg => gram_eq_fromRealSecond reg)

end Kahler.ComplexCover.Coordinates
