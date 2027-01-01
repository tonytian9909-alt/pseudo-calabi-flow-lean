module

public import Kahler.PathDistance.D1Metric
public import Kahler.LocalPerturbedVolume
import Kahler.ClosedForm

/-! # The smooth Darvas distance on a local primitive atlas

Each competitor has exactly the same length, with the original fixed
mass in the denominator. Equality of the admissible length sets also
covers the case when no path joins the proposed endpoints.
-/
@[expose] public section
namespace Kahler.ComplexCover.Form.LocallyKahler
open MeasureTheory Set
open scoped ComplexOrder

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [TopologicalSpace M]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {a : ComplexCover ι κ M} {G : a.Form} (h : G.LocallyKahler) {f g : M → ℝ}
local notation "B" => Form.metric h.potential

namespace Restricts
variable {h : G.LocallyKahler} {S : a.Form} {T : h.atlas.Form} {φ : ℝ → M → ℝ}
  (r : h.Restricts S T) (p : T.LocallyKahler)
include r p

theorem tangentL1_eq (hf : T.smoothPotential 1 f) (v : M → ℝ) :
    T.tangentL1 f v = S.tangentL1 f v := by
  rw [tangentL1,tangentL1,r.perturbedVolume_eq hf,
    r.wedgeMeasure_eq fun j y hy => (p.positive j y hy).posSemidef]

theorem lengthL1_eq (q : T.SmoothPath φ) :
    T.lengthL1 φ = S.lengthL1 φ :=
  intervalIntegral.integral_congr fun t _ => r.tangentL1_eq p (q.smoothPotential t) _

end Restricts

theorem tangentL1_eq (hf : G.smoothPotential 1 f) (v : M → ℝ) :
    (B).tangentL1 f v = G.tangentL1 f v :=
  h.restricts_metric.tangentL1_eq (Form.locallyKahler_metric h.smooth)
    (h.smoothPotential_iff.mpr hf) v

theorem lengthL1_eq {φ : ℝ → M → ℝ} (p : G.SmoothPath φ) :
    (B).lengthL1 φ = G.lengthL1 φ :=
  h.restricts_metric.lengthL1_eq (Form.locallyKahler_metric h.smooth) (h.smoothPath_iff.mpr p)

theorem lengthsL1_eq (f g : M → ℝ) : (B).lengthsL1 f g = G.lengthsL1 f g := by
  ext r
  unfold lengthsL1
  simp only [mem_ofPred_eq,h.smoothPath_iff]
  exact exists_congr fun φ => and_congr_right fun p => by rw [h.lengthL1_eq p]

theorem distanceL1_eq (f g : M → ℝ) : (B).distanceL1 f g = G.distanceL1 f g :=
  congrArg sInf (h.lengthsL1_eq f g)

end Kahler.ComplexCover.Form.LocallyKahler
