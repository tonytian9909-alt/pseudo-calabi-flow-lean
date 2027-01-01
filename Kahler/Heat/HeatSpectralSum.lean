module

public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # From spectral projections to a heat sum

In Tian–Zheng (5.35a) the bound on each projection grows polynomially
in the dyadic frequency. The exponential multiplier pays for one
additional power, leaving a summable geometric series. No ordering,
multiplicity bound or gap for the spectrum is needed. -/

@[expose] public section
noncomputable section
namespace Kahler.HeatSpectral
open Finset

variable {ι : Type*} {s : Finset ι} {L w : ι → ℝ} {r V C : ℝ} {N : ℕ}

/-- One explicit choice, independent of the volume, time and spectral data. -/
def cost (N : ℕ) : ℝ := 1 + 2 * (2^N * ((N+1).factorial : ℝ))

theorem cost_pos (N : ℕ) : 0 < cost N := by
  unfold cost
  positivity

/-- Estimate on the shell with lower edge 2^j/r and upper edge 2^(j+1)/r. -/
theorem shell (j N : ℕ) :
    Real.exp (-((2:ℝ)^j)) * (2^(j+1) : ℝ)^N ≤
      (2^N * ((N+1).factorial : ℝ)) * (1/2)^j := by
  have hp : 0 < (2 : ℝ)^j := by positivity
  have fact := (div_le_iff₀ (by positivity : 0 < ((N+1).factorial : ℝ))).mp
    (Real.pow_div_factorial_le_exp _ hp.le (N+1))
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), one_div, inv_pow, pow_succ]
  apply le_of_mul_le_mul_right _ hp
  calc
    _ = (2 : ℝ)^N * (2^j : ℝ)^(N+1) := by rw [mul_pow, pow_succ]; ring
    _ ≤ 2^N * (Real.exp (2^j) * ((N+1).factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left fact (by positivity)
    _ = _ := by
      rw [mul_assoc (Real.exp _), mul_assoc _ _ ((2:ℝ)^j), inv_mul_cancel₀ hp.ne']
      ring

/-- A cumulative distribution bound at each cutoff suffices. The zero
eigenvalues all belong to the initial interval [0,1/r]. -/
theorem cutoff_le (hr : 0 < r) (hL : ∀ i ∈ s, 0 ≤ L i) (hw : ∀ i ∈ s, 0 ≤ w i)
    {B : ℕ → ℝ} (cap : ∀ j : ℕ, ∑ i ∈ s with L i ≤ 2^j / r, w i ≤ B j) (J : ℕ) :
    ∑ i ∈ s with L i ≤ 2^J / r, Real.exp (-r * L i) * w i ≤
      B 0 + ∑ j ∈ range J, Real.exp (-(2^j)) * B (j+1) := by
  induction J with
  | zero =>
    rw [sum_range_zero, add_zero]
    refine le_trans (sum_le_sum fun i hi => ?_) (cap 0)
    have mem := (mem_filter.mp hi).1
    exact mul_le_of_le_one_left (hw i mem)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) (hL i mem)))
  | succ j ih =>
    rw [sum_range_succ, ← add_assoc]
    refine le_trans ?_ (add_le_add ih
      (mul_le_mul_of_nonneg_left (cap (j+1)) (Real.exp_pos _).le))
    rw [mul_sum, sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    by_cases below : L i ≤ 2^j / r
    · rw [ite_eq_left below]
      split
      · exact le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le (hw i hi))
      · exact add_nonneg (mul_nonneg (Real.exp_pos _).le (hw i hi)) le_rfl
    · rw [ite_eq_right below, zero_add]
      split
      · apply mul_le_mul_of_nonneg_right _ (hw i hi)
        rw [Real.exp_le_exp, neg_mul, neg_le_neg_iff, mul_comm r]
        exact ((div_lt_iff₀ hr).mp (not_le.mp below)).le
      · exact le_rfl

/-- The number of terms and the final spectral cutoff do not occur
in the estimate. The growth order N may also be zero. -/
theorem sum_le (hr : 0 < r) (hv : 0 < V) (hc : 0 ≤ C)
    (hL : ∀ i ∈ s, 0 ≤ L i) (hw : ∀ i ∈ s, 0 ≤ w i)
    (cap : ∀ j : ℕ, ∑ i ∈ s with L i ≤ 2^j / r, w i ≤ C * (2^j : ℝ)^N / V) :
    ∑ i ∈ s, Real.exp (-r * L i) * w i ≤ cost N * C / V := by
  obtain ⟨A,upper⟩ := (s.finite_toSet.image L).bddAbove
  obtain ⟨J,hJ⟩ := pow_unbounded_of_one_lt (A*r) (by norm_num : (1:ℝ) < 2)
  have cut := cutoff_le hr hL hw cap J
  have all : ∀ i ∈ s, L i ≤ 2^J / r := fun i hi =>
    (le_div_iff₀ hr).mpr ((mul_le_mul_of_nonneg_right
      (upper (Set.mem_image_of_mem L hi)) hr.le).trans hJ.le)
  rw [filter_true_of_mem all, pow_zero, one_pow, mul_one] at cut
  let D := 2^N * ((N+1).factorial : ℝ)
  have geo : (∑ j ∈ range J, (1/2 : ℝ)^j) ≤ 2 := by
    linarith only [geom_sum_mul_neg (1/2 : ℝ) J, pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) J]
  have hD : 0 ≤ D := by unfold D; positivity
  calc
    _ ≤ _ := cut
    _ ≤ C/V + (D * (∑ j ∈ range J, (1/2 : ℝ)^j)) * (C/V) := by
      rw [mul_sum, sum_mul]
      refine add_le_add le_rfl (sum_le_sum fun j _ => ?_)
      calc
        _ = Real.exp (-(2^j)) * (2^(j+1) : ℝ)^N * (C/V) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (shell j N) (div_nonneg hc hv.le)
    _ ≤ C/V + D * 2 * (C/V) := add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left geo hD) (div_nonneg hc hv.le))
    _ = _ := by unfold D cost; ring

/-- Passage to a full spectral sum using the uniform finite estimate. -/
theorem tsum_le (hr : 0 < r) (hv : 0 < V) (hc : 0 ≤ C) (hL : ∀ i, 0 ≤ L i)
    (hw : ∀ i, 0 ≤ w i)
    (cap : ∀ (s : Finset ι) (j : ℕ), ∑ i ∈ s with L i ≤ 2^j / r, w i ≤ C * (2^j : ℝ)^N / V) :
    Summable (fun i => Real.exp (-r * L i) * w i) ∧
      (∑' i, Real.exp (-r * L i) * w i) ≤ cost N * C / V := by
  have nn : 0 ≤ (fun i => Real.exp (-r * L i) * w i) :=
    fun i => mul_nonneg (Real.exp_pos _).le (hw i)
  have bound := fun s => sum_le hr hv hc (fun i _ => hL i) (fun i _ => hw i) (cap s)
  have summ := summable_of_sum_le nn bound
  exact ⟨summ,summ.tsum_le_of_sum_le bound⟩

end Kahler.HeatSpectral
