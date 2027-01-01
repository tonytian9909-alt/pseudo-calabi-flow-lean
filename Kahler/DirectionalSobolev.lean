module

public import Kahler.DirectionalJet
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Positivity

/-! # Directional Sobolev estimates on precompact open sets

A finite set of directions suffices for all positive orders. The direction
detecting the norm can change with the point. Summing the moments avoids
selecting a measurable maximizing direction.
-/
@[expose] public section
noncomputable section
namespace Kahler
open Set MeasureTheory
open scoped ContDiff

variable {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [NormedAddCommGroup B] [NormedSpace ℝ B]
  (ν : Measure E) {U D : Set E} {q : ℝ}

/-- Sum of the classical derivative moments, rooted only after summation. -/
def coordinateSobolev (V : Set E) (k : ℕ) (q : ℝ) (f : E → B) : ℝ :=
  (∑ j ∈ Finset.range (k+1), ∫ y in V, ‖iteratedFDeriv ℝ j f y‖ ^ q ∂ν) ^ q⁻¹

theorem moment_of_coordinateSobolev {V : Set E} {k j : ℕ} {f : E → B} {A : ℝ}
    (hq : 0 < q) (hA : 0 ≤ A) (cap : coordinateSobolev ν V k q f ≤ A) (hj : j ≤ k) :
    (∫ y in V, ‖iteratedFDeriv ℝ j f y‖ ^ q ∂ν) ≤ A ^ q := by
  let m (i : ℕ) := ∫ y in V, ‖iteratedFDeriv ℝ i f y‖ ^ q ∂ν
  have nn (i : ℕ) (_ : i ∈ Finset.range (k+1)) : 0 ≤ m i :=
    integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  exact (Finset.single_le_sum nn (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).trans
    ((Real.rpow_inv_le_iff_of_pos (Finset.sum_nonneg nn) hA hq).mp cap)

variable [BorelSpace E] [IsFiniteMeasureOnCompacts ν]

theorem smooth_moment_integrable (ho : IsOpen U) (hd : IsCompact D) (sub : D ⊆ U)
    (hq : 0 < q) {f : E → B} (hf : ContDiffOn ℝ ∞ f U) (j : ℕ) :
    IntegrableOn (fun y => ‖iteratedFDeriv ℝ j f y‖ ^ q) D ν := by
  have c : ContinuousOn (iteratedFDeriv ℝ j f) D := fun x hx =>
    ((hf.contDiffAt (ho.mem_nhds (sub hx))).continuousAt_iteratedFDeriv
      (by simp)).continuousWithinAt
  exact (c.norm.rpow_const fun _ _ => .inr hq.le).integrableOn_compact hd

variable [FiniteDimensional ℝ E]

/-- Uniform directional estimates on any precompact open subset
control every positive order through k+1 on any given compact set. -/
theorem positive_moments_of_directional {T : Type*} (f : T → E → B) (P : T → Prop)
    (ho : IsOpen U) (hd : IsCompact D) (sub : D ⊆ U) (hq : 0 < q) (k : ℕ)
    (reg : ∀ t, P t → ContDiffOn ℝ ∞ (f t) U)
    (bound : ∀ V, IsOpen V → IsCompact (closure V) → closure V ⊆ U →
      ∀ v : E, ‖v‖ ≤ 1 → ∃ L : ℝ, 0 ≤ L ∧ ∀ t, P t →
        coordinateSobolev ν V k q (fun z => fderiv ℝ (f t) z v) ≤ L) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t, P t → ∀ j : ℕ, j ≤ k →
      (∫ y in D, ‖iteratedFDeriv ℝ (j+1) (f t) y‖ ^ q ∂ν) ≤ A := by
  obtain ⟨V,op,inside,src,compact⟩ := exists_open_between_and_isCompact_closure hd ho sub
  obtain ⟨s,unit,test⟩ := exists_directional_bounds E B
  choose! L nn cap using bound V op compact src
  refine ⟨2 ^ q * ∑ v ∈ s, L v ^ q, mul_nonneg (by positivity)
    (Finset.sum_nonneg fun v hv => Real.rpow_nonneg (nn v (unit v hv)) _), ?_⟩
  intro t ht j hj
  let m (v y : E) := ‖iteratedFDeriv ℝ j (fun z => fderiv ℝ (f t) z v) y‖ ^ q
  have dm (v y : E) : 0 ≤ m v y := Real.rpow_nonneg (norm_nonneg _) _
  have int (v : E) : IntegrableOn (m v) (closure V) ν :=
    smooth_moment_integrable ν ho compact src hq
      (((reg t ht).fderiv_of_isOpen ho (m := ∞) (by simp)).clm_apply contDiffOn_const) j
  have small (v : E) (_ : v ∈ s) : Integrable (m v) (ν.restrict D) :=
    (int v).mono_set (inside.trans subset_closure)
  calc
    _ ≤ ∫ y in D, 2 ^ q * ∑ v ∈ s, m v y ∂ν := by
      refine setIntegral_mono_on (smooth_moment_integrable ν ho hd sub hq (reg t ht) _)
        ((integrable_finsetSum s small).const_mul _) hd.measurableSet ?_
      intro y hy
      obtain ⟨v,hv,h⟩ := test j (f t) y
        (((reg t ht).contDiffAt (ho.mem_nhds (sub hy))).of_le (by simp))
      refine (Real.rpow_le_rpow (norm_nonneg _) h hq.le).trans ?_
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg _)]
      exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (f := fun v => m v y) (fun v _ => dm v y) hv) (by positivity)
    _ ≤ _ := by
      rw [integral_const_mul, integral_finsetSum s small]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v hv => ?_) (by positivity)
      exact (setIntegral_mono_set ((int v).mono_set subset_closure)
        (ae_of_all (ν.restrict V) (dm v)) (Filter.Eventually.of_forall inside)).trans
        (moment_of_coordinateSobolev ν hq (nn v (unit v hv)) (cap v (unit v hv) t ht) hj)

end Kahler
