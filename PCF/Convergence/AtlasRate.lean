module

public import PCF.CkAlphaEstimate.HigherNorm
public import PCF.Convergence.Rate
public import Kahler.Energy.CoverAubinCocycleSegment
import Kahler.HolderSpaces.UnitBallInterpolation

/-! # Potential and metric errors in the same atlas as the higher estimates

This construction uses only the smooth family of potentials. The chart
radii are those used by the interior regularity argument.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow
open Kahler Spatial PCF.ParabolicTheory.Higher
open scoped Matrix.Norms.Operator

variable {H X κ : Type*} [MetricSpace X] [Finite κ]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {c : ContinuationEstimates.CoverFamily a H}
  (w : a.UnitAtlas) (sm : ∀ h, a.SmoothScalar (c.φ h))

omit [Finite κ] in
theorem smooth_sub (sm : ∀ h, a.SmoothScalar (c.φ h)) (u v : H) :
    a.SmoothScalar (c.φ u - c.φ v) := fun i => (sm u i).sub (sm v i)

def atlasErrors (w : a.UnitAtlas) (sm : ∀ h, a.SmoothScalar (c.φ h)) : Errors H where
  potential k u v := ballNorm (a.localScalar (c.φ u - c.φ v)) k
  metric k u v := ballNorm ((c.u u).metric - (c.u v).metric) k
  potential_nonneg k u v := (w.scalar (smooth_sub sm u v)).nonneg k
  metric_nonneg k u v :=
    (w.metric ((c.represents v).diff (c.represents u)) (smooth_sub sm u v)).nonneg k

namespace atlasErrors

theorem point (k : ℕ) (u v : H) (x : X) :
    |c.φ u x - c.φ v x| ≤ (atlasErrors w sm).potential k u v :=
  w.point (smooth_sub sm u v) k x

theorem zeroth [Nonempty X] (u v : H) (B : ℝ) (h : ∀ x, |c.φ u x - c.φ v x| ≤ B) :
    (atlasErrors w sm).potential 0 u v ≤ B := by
  refine ballNorm_le (f := a.localScalar (c.φ u - c.φ v)) (k := 0)
    ((abs_nonneg _).trans (h (Classical.arbitrary X))) fun i j hj x _ => ?_
  rw [Nat.eq_zero_of_le_zero hj, norm_iteratedFDeriv_zero, Real.norm_eq_abs]
  exact h (a.e i x)

theorem triangle (k : ℕ) (u v : H) :
    (atlasErrors w sm).potential k u v ≤ chartSize c k u + chartSize c k v :=
  (w.scalar (sm u)).sub_le (w.scalar (sm v)) k

theorem interpolate (k : ℕ) (u v : H) :
    (atlasErrors w sm).potential k u v ^ 2 ≤ 36 ^ (k*k) *
      ((atlasErrors w sm).potential 0 u v * (atlasErrors w sm).potential (2*k) u v) :=
  (w.scalar (smooth_sub sm u v)).interpolate k

theorem metric_control (k : ℕ) (u v : H) :
    (atlasErrors w sm).metric k u v ≤ (n : ℝ) * (atlasErrors w sm).potential (k+2) u v := by
  have h := w.metric_control ((c.represents v).diff (c.represents u)) (smooth_sub sm u v) k
  rw [Fintype.card_fin] at h
  exact h

/-- The concrete total error controls each actual chart derivative. -/
theorem derivatives (k : ℕ) (u v : H) (i : κ) {x : Fin n → ℂ} (hx : x ∈ Metric.ball 0 1)
    {j l : ℕ} (hj : j ≤ k+2) (hl : l ≤ k) :
    ‖iteratedFDeriv ℝ j ((c.φ u - c.φ v) ∘ a.e i) x‖ +
      ‖iteratedFDeriv ℝ l ((c.u u).metric i - (c.u v).metric i) x‖ ≤
    (atlasErrors w sm).total k u v :=
  add_le_add ((w.scalar (smooth_sub sm u v)).le i hj hx)
    ((w.metric ((c.represents v).diff (c.represents u)) (smooth_sub sm u v)).le i hl hx)

end atlasErrors
end PCF.Flow
