module

public import Kahler.ExponentialEnergy
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Changing scale at fixed supremum in exponential energy estimates

An integer multiplier N is chosen once for the scale d, before the
exponent or the potential. Applying the input at kN controls the target
at k. The energy grows by at most max(1,d) when E ≥ 1.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Set

variable {X : Type*} {d : ℝ}

theorem rescaled_isGreatest {u : X → ℝ} (hd : 0 < d) (top : IsGreatest (range u) (-1)) :
    IsGreatest (range (fun x => d * (u x + 1) - 1)) (-1) := by
  apply scaledPotential_max (z := fun x => u x + 1) hd
  obtain ⟨x,hx⟩ := top.1
  refine ⟨⟨x,by simp [hx]⟩,?_⟩
  rintro _ ⟨y,rfl⟩
  linarith only [top.2 (mem_range_self y)]

/-- The two inequalities on the multiplier control the constant and
the nonconstant parts of the exponent separately. -/
theorem rescaled_exponent_le {N k t : ℝ} (hN : 1 ≤ N) (scale : 1 ≤ N*d)
    (hk : 0 ≤ k) (ht : t ≤ -1) :
    -k*t ≤ -(k*N)*(d*(t+1)-1) := by
  have h : t+1 ≤ 0 := by linarith only [ht]
  have q : N*(d*(t+1)-1) ≤ t := by
    linarith only [mul_le_mul_of_nonpos_right scale h,hN]
  exact (mul_le_mul_of_nonpos_left q (neg_nonpos.mpr hk)).trans_eq (by ring)

theorem rescaled_energy_le {e : ℝ} (he : 1 ≤ e) :
    d*e + 1 - d ≤ max 1 d * e := by
  have h := mul_le_mul_of_nonneg_right (le_max_right 1 d) (sub_nonneg.mpr he)
  linarith only [h,le_max_left (1:ℝ) d]

variable [TopologicalSpace X] {n : ℕ} {p : (X → ℝ) → Prop} {E : (X → ℝ) → ℝ}

/-- Only monotonicity on continuous functions and normalization of
the averaging functional are needed for the transfer. -/
theorem ExponentialEnergy.of_rescaled {ν : (X → ℝ) → ℝ}
    (mono : ∀ f g, Continuous f → Continuous g → f ≤ g → ν f ≤ ν g)
    (hd : 0 < d)
    (lower : ∀ u, p u → Continuous u → IsGreatest (range u) (-1) → 1 ≤ E u)
    (h : ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ k : ℕ, 0 < k → ∀ u, p u → Continuous u →
      IsGreatest (range u) (-1) →
      Real.log (ν (fun x => Real.exp (-(k:ℝ) * (d*(u x+1)-1)))) ≤
        A*(k:ℝ)^(1+n)*(d*E u+1-d)+B) :
    ExponentialEnergy n ν p E := by
  intro unit
  obtain ⟨A,B,hA,hB,est⟩ := h
  obtain ⟨N,big⟩ := exists_nat_gt (1/d)
  have pos : 0 < N := Nat.cast_pos.mp ((one_div_pos.mpr hd).trans big)
  have scale : 1 ≤ (N:ℝ)*d := ((div_lt_iff₀ hd).mp big).le
  have hm : 0 < max 1 d := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨A*(N:ℝ)^(1+n)*max 1 d,B,by positivity,hB,?_⟩
  intro k hk u hu cu top
  have ck : Continuous (fun x => Real.exp (-(k:ℝ)*u x)) := (continuous_const.mul cu).rexp
  have positive : 0 < ν (fun x => Real.exp (-(k:ℝ)*u x)) := by
    refine zero_lt_one.trans_le (unit ▸ mono _ _ continuous_const ck ?_)
    intro x
    exact Real.one_le_exp_iff.mpr (mul_nonneg_of_nonpos_of_nonpos
      (neg_nonpos.mpr (Nat.cast_nonneg _)) ((top.2 (mem_range_self x)).trans (by norm_num)))
  refine le_trans (Real.log_le_log positive ?_) ((est (k*N) (Nat.mul_pos hk pos) u hu cu top).trans ?_)
  · refine mono _ _ ck (continuous_const.mul
      ((continuous_const.mul (cu.add continuous_const)).sub continuous_const)).rexp fun x => ?_
    rw [Real.exp_le_exp, Nat.cast_mul]
    exact rescaled_exponent_le (Nat.one_le_cast.mpr pos) scale (Nat.cast_nonneg _)
      (top.2 (mem_range_self x))
  · refine add_le_add_left (le_trans
      (mul_le_mul_of_nonneg_left (rescaled_energy_le (d := d) (lower u hu cu top))
        (by positivity)) ?_) _
    rw [Nat.cast_mul,mul_pow]
    exact le_of_eq (by ring)

theorem ExponentialEnergy.of_rescaled_integral [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (hd : 0 < d)
    (lower : ∀ u, p u → Continuous u → IsGreatest (range u) (-1) → 1 ≤ E u)
    (h : ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ k : ℕ, 0 < k → ∀ u, p u → Continuous u →
      IsGreatest (range u) (-1) →
      Real.log (∫ x, Real.exp (-(k:ℝ) * (d*(u x+1)-1)) ∂μ) ≤
        A*(k:ℝ)^(1+n)*(d*E u+1-d)+B) :
    ExponentialEnergy n (fun f => ∫ x, f x ∂μ) p E := by
  refine of_rescaled ?_ hd lower h
  intro f g cf cg le
  exact integral_mono (cf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (cg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) le

end Kahler
