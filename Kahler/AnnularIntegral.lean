module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exponential integrability from volume growth

The floor of the positive excess over m partitions the space into the
inner region and unit annuli. The geometric ratio is exp (A − D), as
in Tian–Zheng (3.39). No metric assumptions on the level function enter.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Set

theorem annular_integral {A D : ℝ} (ha : 0 ≤ A) (hd : A < D) :
    ∃ K : ℝ, 0 < K ∧ ∀ {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
      (f : X → ℝ), Measurable f → ∀ m V : ℝ, 0 ≤ m → 0 ≤ V →
      (∀ R : ℝ, 1 ≤ R → μ.real {x | f x < R} ≤ V * Real.exp (A * R)) →
      (∫ x, Real.exp (-D * max (f x - m) 0) ∂μ) ≤ K * V * Real.exp (A * m) := by
  have hr : Real.exp (A - D) < 1 := Real.exp_lt_one_iff.mpr (sub_neg.mpr hd)
  have geom := hasSum_geometric_of_lt_one (Real.exp_pos _).le hr
  refine ⟨Real.exp A * (1 - Real.exp (A - D))⁻¹,
    mul_pos (Real.exp_pos _) (inv_pos.mpr (sub_pos.mpr hr)), ?_⟩
  intro X _ μ _ f hf m V hm _ volume
  let r (x : X) := max (f x - m) 0
  let j (x : X) := ⌊r x⌋₊
  let S (i : ℕ) := j ⁻¹' {i}
  let g (x : X) := Real.exp (-D * r x)
  have mr : Measurable r := (hf.sub_const m).max measurable_const
  have ms (i) : MeasurableSet (S i) := (measurableSet_singleton i).preimage mr.nat_floor
  have cover : ⋃ i, S i = univ := eq_univ_iff_forall.mpr fun x => mem_iUnion.mpr ⟨j x, rfl⟩
  have dn := neg_nonpos.mpr (ha.trans hd.le)
  have int : Integrable g μ := by
    have meas : Measurable g := (measurable_const.mul mr).exp
    refine (integrable_const (μ := μ) (1 : ℝ)).mono meas.aestronglyMeasurable ?_
    refine ae_of_all _ fun x => ?_
    rw [norm_one, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg dn (le_max_right _ _)
  have sum := hasSum_integral_iUnion ms (pairwise_disjoint_fiber j) int.integrableOn
  rw [cover, setIntegral_univ] at sum
  have cmp := geom.mul_left (V * Real.exp (A * (m + 1)))
  refine (hasSum_le ?_ sum cmp).trans_eq ?_
  · intro i
    have sub : S i ⊆ {x | f x < m + i + 1} := by
      intro x hx
      have upper := Nat.lt_floor_add_one (r x)
      rw [show ⌊r x⌋₊ = i from hx] at upper
      exact show f x < m + i + 1 by linarith only [(le_max_left (f x - m) 0).trans_lt upper]
    have count := (measureReal_mono (μ := μ) sub).trans
      (volume _ (by linarith [Nat.cast_nonneg (α := ℝ) i]))
    have cap (x : X) (hx : x ∈ S i) : g x ≤ Real.exp (-D * i) := by
      have lo := Nat.floor_le (show 0 ≤ r x from le_max_right _ _)
      rw [show ⌊r x⌋₊ = i from hx] at lo
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left lo dn)
    have part := setIntegral_mono_on int.integrableOn
      (integrable_const (μ := μ) (Real.exp (-D * i))).integrableOn (ms i) cap
    rw [setIntegral_const, smul_eq_mul] at part
    refine (part.trans (mul_le_mul_of_nonneg_right count (Real.exp_pos _).le)).trans_eq ?_
    rw [mul_assoc, ← Real.exp_add, ← Real.exp_natCast_mul, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  · rw [mul_add A m, mul_one, Real.exp_add]
    ring

end Kahler
