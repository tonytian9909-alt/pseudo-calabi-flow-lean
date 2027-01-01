module

public import Mathlib.MeasureTheory.Function.L2Space

/-! # The real L² positive cone detects order by pairing

No local compactness, finite volume or regularity of the measure is
needed. The negative part itself is a permissible test.
-/
@[expose] public section
namespace Kahler
open MeasureTheory
open scoped RealInnerProductSpace

theorem l2_nonneg_iff_inner_nonneg {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (u : Lp ℝ 2 μ) :
    0 ≤ u ↔ ∀ h : Lp ℝ 2 μ, 0 ≤ h → 0 ≤ ⟪h,u⟫ := by
  constructor
  · intro hu h hh
    rw [L2.inner_def]
    apply integral_nonneg_of_ae
    filter_upwards [(Lp.coeFn_nonneg u).mpr hu,(Lp.coeFn_nonneg h).mpr hh] with x hx hy
    rw [Real.inner_apply]
    exact mul_nonneg hy hx
  intro le
  let v := Lp.negPart u
  have pos : 0 ≤ v := by
    apply (Lp.coeFn_nonneg v).mp
    filter_upwards [Lp.coeFn_negPart_eq_max u] with x hx
    exact (le_max_right _ _).trans_eq hx.symm
  have eq : ⟪v,u⟫ = -‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def,L2.inner_def,← integral_neg]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_negPart_eq_max u] with x hx
    rw [Real.inner_apply,Real.inner_apply,show v x = _ from hx]
    rcases le_total 0 (-u x) with h | h
    · rw [max_eq_left h, neg_mul_neg,neg_mul]
    · rw [max_eq_right h, zero_mul,zero_mul,neg_zero]
  have h := le v pos
  rw [eq,neg_nonneg] at h
  have z := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _)))
  apply (Lp.coeFn_nonneg u).mp
  have ez : v =ᵐ[μ] (fun _ => 0) := Lp.eq_zero_iff_ae_eq_zero.mp z
  filter_upwards [ez,Lp.coeFn_negPart_eq_max u] with x hx he
  exact neg_nonpos.mp ((le_max_left _ _).trans_eq (he.symm.trans hx))

end Kahler
