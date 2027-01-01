module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-! # Pointwise absorption for small log density

Cheng–Tian (4.206)–(4.209). Pointwise absorption.

The order of choices matters. First fix uniform constants for the static
estimates at |F| ≤ 1, then K, then the admissible size of F. In addition
to (4.207), we arrange K‖F‖∞ ≤ 1 to keep mixed coefficients uniform in K.
-/

@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.SmallF

/-- A non-sharp version of Young's inequality, valid also at zero. -/
theorem young {x y a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    x ^ a * y ^ b ≤ x ^ (a + b) + y ^ (a + b) := by
  rw [Real.rpow_add_of_nonneg hx ha hb, Real.rpow_add_of_nonneg hy ha hb]
  rcases le_total x y with h | h
  · exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx h ha)
      (Real.rpow_nonneg hy b)).trans (le_add_of_nonneg_left (by positivity))
  · exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hy h hb)
      (Real.rpow_nonneg hx a)).trans (le_add_of_nonneg_right (by positivity))

/-- v is a bound for |F| on the entire time interval. -/
def threshold (K : ℝ) : ℝ := min 1 ((64 * K)⁻¹)

theorem threshold_pos {K : ℝ} (hK : 0 < K) : 0 < threshold K := by
  unfold threshold
  positivity

theorem smallness {K v : ℝ} (hK : 0 < K) (hv : 0 ≤ v) (hvK : v ≤ threshold K) :
    K * v ≤ 1 ∧ 16 * K * v ^ 2 < 1 / 2 := by
  obtain ⟨h1, h2⟩ := le_min_iff.mp hvK
  rw [← one_div, le_div_iff₀ (by positivity)] at h2
  constructor
  · linarith only [h2]
  · linarith only [h2, mul_le_mul_of_nonneg_left h1 (mul_nonneg hK.le hv)]

theorem exp_le_two {x : ℝ} (hx : x ≤ 1 / 2) : Real.exp x ≤ 2 := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
  linarith only [h, mul_le_mul_of_nonneg_left hx (Real.exp_pos x).le]

theorem weight_le_two {K v f : ℝ} (hK : 0 < K) (hv : 0 ≤ v)
    (hvK : v ≤ threshold K) (hf : |f| ≤ v) : Real.exp (K * f ^ 2) ≤ 2 := by
  apply exp_le_two
  have hsq := pow_le_pow_left₀ (abs_nonneg f) hf 2
  rw [sq_abs] at hsq
  linarith only [(smallness hK hv hvK).2, mul_le_mul_of_nonneg_left hsq hK.le]

/-- The terms in the last three lines of (4.206) combined under a single
integral. Here g = |∇F|², a = 1 + tr, b = |∇P|² and e = exp(K F²). -/
def source (p K C v u e g a b : ℝ) : ℝ :=
  p * u ^ p * (-(2*K - 16*K^2*v^2 - 1/(2*(p-1))) * g + C * (2*K*v + 1) * a) +
  C * p * (p-1) * u ^ (p-1) * e * a^2 + C * K * v * p * u ^ p * a +
  C * p * u ^ (p-1) * e * a^2 + 32 * p^2 * u ^ p * e * b

/-- Constant in the mixed-term estimate. It is independent of K. -/
def mixedCoeff (p C : ℝ) : ℝ := 4*C*p + 2*C*p^2 + 64*p^2

theorem mixedCoeff_nonneg {p C : ℝ} (hp : 0 ≤ p) (hC : 0 ≤ C) :
    0 ≤ mixedCoeff p C := by
  unfold mixedCoeff
  positivity

theorem coercive_term {p K v u g : ℝ} (hp : 1 < p) (hK : 0 < K)
    (hKp : 2 * (1 / (2 * (p - 1))) ≤ K) (hv : 0 ≤ v) (hvK : v ≤ threshold K)
    (hu : 0 ≤ u) (hg : 0 ≤ g) (hug : u ≤ 2 * g) :
    K / 2 * u ^ (p + 1) ≤ p * u ^ p * (2*K - 16*K^2*v^2 - 1/(2*(p-1))) * g := by
  have hp0 : 0 < p := by linarith
  have h1 : K ≤ 2*K - 16*K^2*v^2 - 1/(2*(p-1)) := by
    linarith only [hKp, mul_le_mul_of_nonneg_left (smallness hK hv hvK).2.le hK.le]
  have h2 : K ≤ p * (2*K - 16*K^2*v^2 - 1/(2*(p-1))) :=
    h1.trans (le_mul_of_one_le_left (hK.le.trans h1) hp.le)
  rw [Real.rpow_add_one' hu (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hug (show 0 ≤ K * u ^ p by positivity),
    mul_le_mul_of_nonneg_right h2 (show 0 ≤ u ^ p * g by positivity)]

/-- Pointwise precursor of (4.208). This keeps the high moment on the
right until the trace and pressure inequalities have both been applied. -/
theorem source_le {p K C v u e g a b : ℝ} (hp : 1 < p) (hK : 0 < K)
    (hKp : 2 * (1 / (2 * (p - 1))) ≤ K) (hC : 0 ≤ C)
    (hv : 0 ≤ v) (hvK : v ≤ threshold K) (hu : 0 ≤ u) (he : e ≤ 2)
    (hg : 0 ≤ g) (hug : u = e * g) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    source p K C v u e g a b ≤
      -(K / 2) * u ^ (p+1) + mixedCoeff p C * (u ^ (p+1) + a ^ (p+1) + b ^ (p+1)) := by
  have hp0 : 0 < p := by linarith
  have hmain := coercive_term hp hK hKp hv hvK hu hg
    (hug.le.trans (mul_le_mul_of_nonneg_right he hg))
  let S := u ^ (p+1) + a ^ (p+1) + b ^ (p+1)
  have hua : u ^ p * a ≤ S := by
    have h := young hu ha hp0.le (show (0 : ℝ) ≤ 1 by norm_num)
    rw [Real.rpow_one] at h
    exact h.trans (le_add_of_nonneg_right (by positivity))
  have hub : u ^ p * b ≤ S := by
    have h := young hu hb hp0.le (show (0 : ℝ) ≤ 1 by norm_num)
    rw [Real.rpow_one] at h
    exact h.trans (add_le_add_left (le_add_of_nonneg_right (by positivity)) _)
  have hua₂ : u ^ (p-1) * a^2 ≤ S := by
    have h := young hu ha (sub_nonneg.mpr hp.le) (show (0 : ℝ) ≤ 2 by norm_num)
    rw [Real.rpow_two, show p - 1 + 2 = p + 1 by ring] at h
    exact h.trans (le_add_of_nonneg_right (by positivity))
  have h1 : (3*K*v + 1) * (u ^ p * a) ≤ 4 * S := by
    have hkv := (smallness hK hv hvK).1
    exact mul_le_mul (by linarith only [hkv]) hua (by positivity) (by norm_num)
  have h2 : e * (u ^ (p-1) * a^2) ≤ 2 * S :=
    mul_le_mul he hua₂ (by positivity) (by norm_num)
  have h3 : e * (u ^ p * b) ≤ 2 * S :=
    mul_le_mul he hub (by positivity) (by norm_num)
  have h4 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ C * p by positivity)
  have h5 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ C * p^2 by positivity)
  have h6 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 32 * p^2 by positivity)
  unfold source mixedCoeff
  unfold S at h4 h5 h6
  linarith only [hmain, h4, h5, h6]

end PCF.ContinuationEstimates.SmallF
