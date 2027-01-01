module

public import Kahler.HolderSpaces.LittleHolder

/-! # Lowering the Hölder exponent

The remaining positive power of the distance gives a joint modulus
on the diagonal. No continuity of the higher seminorm is required.
-/
@[expose] public section
noncomputable section
namespace Kahler.Little
open Filter
open scoped Topology NNReal

variable {X B A : Type*} [MetricSpace X] [NormedAddCommGroup B] [NormedSpace ℝ B]
  [TopologicalSpace A] {α β M : ℝ}

theorem quotient_gap (gap : β < α) {f : X → B}
    (bound : ∀ x y, ‖f x - f y‖ ≤ M * dist x y ^ α) (z : X × X) :
    ‖quotient β f z‖ ≤ M * dist z.1 z.2 ^ (α - β) := by
  rw [norm_quotient, Real.rpow_sub' dist_nonneg (sub_pos.mpr gap).ne', ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (bound _ _) (Real.rpow_nonneg dist_nonneg _)

theorem continuous_quotient_of_gap (hb : 0 < β) (gap : β < α) {f : A → X → B}
    (hf : Continuous (fun z : A × X => f z.1 z.2))
    (bound : ∀ a x y, ‖f a x - f a y‖ ≤ M * dist x y ^ α) :
    Continuous (fun z : A × X × X => quotient β (f z.1) z.2) := by
  have d : Continuous (fun z : A × X × X => dist z.2.1 z.2.2) :=
    continuous_snd.fst.dist continuous_snd.snd
  refine continuous_iff_continuousAt.mpr ?_
  rintro ⟨a,x,y⟩
  by_cases eq : x = y
  · subst y
    have small := ((d.rpow_const (p := α - β) (fun _ => .inr (sub_pos.mpr gap).le)).const_mul M).tendsto (a,x,x)
    simp only [dist_self, Real.zero_rpow (sub_pos.mpr gap).ne', mul_zero] at small
    rw [ContinuousAt, quotient_diag, tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun z => quotient_gap gap (bound z.1) z.2) small
  · exact (((d.continuousAt (x := (a,x,y))).rpow_const (p := β) (.inr hb.le)).inv₀
      (Real.rpow_pos_of_pos (dist_pos.mpr eq) β).ne').smul
      (((hf.comp (continuous_fst.prodMk continuous_snd.fst)).sub
        (hf.comp (continuous_fst.prodMk continuous_snd.snd))).continuousAt)

theorem continuous_quotient_lipschitz (hb : 0 < β) (lt : β < 1)
    {K : ℝ≥0} {f : X → B} (hl : LipschitzWith K f) : Continuous (quotient β f) := by
  have h := continuous_quotient_of_gap (A := Unit) (f := fun _ => f) (M := K)
    hb lt (hl.continuous.comp continuous_snd) (fun _ x y => by
      rw [← dist_eq_norm, Real.rpow_one]
      exact hl.dist_le_mul x y)
  exact h.comp ((continuous_const (y := ())).prodMk continuous_id)

def ofLipschitz (hb : 0 < β) (lt : β < 1) {K : ℝ≥0} {f : X → B}
    (hl : LipschitzWith K f) : Space β X B :=
  lift f hl.continuous (continuous_quotient_lipschitz hb lt hl)

@[simp] theorem ev_ofLipschitz (hb : 0 < β) (lt : β < 1) {K : ℝ≥0} {f : X → B}
    (hl : LipschitzWith K f) (x : X) : ev x (ofLipschitz hb lt hl) = f x := rfl

end Kahler.Little
