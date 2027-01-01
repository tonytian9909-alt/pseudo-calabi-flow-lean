module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp

/-! # Integrating a derivative estimate singular at the starting point

Reverse the interval to apply the one-sided comparison theorem. Only
continuity is needed at zero, where the comparison derivative can diverge.
-/
@[expose] public section
namespace Kahler
open Set

theorem norm_sub_le_of_power_deriv {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {f f' : ℝ → B} {γ C r : ℝ} (hr : 0 ≤ r) (hγ : 0 < γ)
    (hc : ContinuousOn f (Icc 0 r)) (hd : ∀ t ∈ Ioc 0 r, HasDerivAt f (f' t) t)
    (bound : ∀ t ∈ Ioc 0 r, ‖f' t‖ ≤ C * t ^ (γ - 1)) :
    ‖f 0 - f r‖ ≤ C / γ * r ^ γ := by
  let g : ℝ → B := fun t => f (r - t) - f r
  let b : ℝ → ℝ := fun t => C / γ * (r ^ γ - (r - t) ^ γ)
  have rev (t : ℝ) (ht : t ∈ Ico 0 r) : r - t ∈ Ioc 0 r :=
    ⟨sub_pos.mpr ht.2, sub_le_self _ ht.1⟩
  have gc : ContinuousOn g (Icc 0 r) :=
    (hc.comp (f := fun t => r - t) (s := Icc 0 r)
      (continuous_const.sub continuous_id).continuousOn (fun t ht => ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩)).sub continuousOn_const
  have gd (t : ℝ) (ht : t ∈ Ico 0 r) : HasDerivWithinAt g (-(f' (r - t))) (Ici t) t := by
    have d := ((hd _ (rev t ht)).scomp t ((hasDerivAt_id' t).const_sub r)).sub_const (f r)
    simpa only [Function.comp_def, neg_smul, one_smul, g] using d.hasDerivWithinAt (s := Ici t)
  have bc : Continuous b := continuous_const.mul (continuous_const.sub
    ((Real.continuous_rpow_const hγ.le).comp (continuous_const.sub continuous_id)))
  have bd (t : ℝ) (ht : t ∈ Ico 0 r) :
      HasDerivWithinAt b (C * (r - t) ^ (γ - 1)) (Ici t) t := by
    have d := ((hasDerivAt_id' t).const_sub r).rpow_const (p := γ) (.inl (rev t ht).1.ne')
    convert ((d.const_sub (r ^ γ)).const_mul (C / γ)).hasDerivWithinAt (s := Ici t)
      using 1
    field_simp
  have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary' gc gd
    (show ‖g 0‖ ≤ b 0 by simp [g,b]) bc.continuousOn bd
    (fun t ht => by rw [norm_neg]; exact bound _ (rev t ht)) (right_mem_Icc.mpr hr)
  simpa only [g, b, sub_self, Real.zero_rpow hγ.ne', sub_zero] using h

end Kahler
