module

public import PCF.W1pEstimate.Evolution.PressureVolume
public import PCF.W1pEstimate.Static.PressureMixedParts
import Kahler.IntegralGram
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The signed wedge term in Cheng–Tian (4.163)

Exchange P and F in the static mixed flux. The rank-one slot is now
∂F ⊗ ∂̄F. Its pairing with ∂F vanishes, including the term from
differentiating exp(δF²). With the normalization of the Bochner identity,
W is the negative of the positive-slot mixed trace. We bound the squares
of both signed integrals, so either sign can be used in (4.158).

The two losses before Young's inequality are p(p−1) and 2p(n+1).
There is no exponential loss because u = exp(δF²) g. The estimates
do not depend on a bound for F, the smoothing radius or K.
-/

@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.Pressure.Slice
open MeasureTheory Kahler
open PCF.ContinuationEstimates.Static.Pressure

variable {p δ D : ℝ} {n : ℕ}

/-- Common wedge budget in the convention with 4D in both squares. -/
def wedgeCost (p : ℝ) (n : ℕ) : ℝ :=
  max (p*(p-1)) (2*p*(n+1:ℝ)) / 4

theorem wedgeCost_le : wedgeCost p n ≤ D ↔ p*(p-1) ≤ 4*D ∧ 2*p*(n+1:ℝ) ≤ 4*D := by
  rw [wedgeCost, div_le_iff₀' (by norm_num : (0:ℝ) < 4), max_le_iff]

theorem wedgeCost_nonneg (hp : 2 ≤ p) : 0 ≤ wedgeCost p n := by
  have h : 0 ≤ p := by linarith
  exact div_nonneg ((show 0 ≤ 2*p*(n+1:ℝ) by positivity).trans (le_max_right _ _))
    (by norm_num)

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] (a : Slice X)
  {G H W M₁ M₃ : X → ℝ}

def wedgeGrad (p δ : ℝ) (M₁ : X → ℝ) : ℝ :=
  p * Signed.m₁ a.μ p (a.u δ) (fun x => Real.exp (δ * a.F x ^ 2)) M₁

def wedgeHess (p δ : ℝ) (M₃ : X → ℝ) : ℝ := -a.tested p δ M₃

variable [CompactSpace X] [BorelSpace X]

/-- The Hessian contribution keeps its minus sign. The factor p restores
the multiplier of the evolution test from the static formula. -/
theorem integrationWedge (hp : 2 ≤ p) (cw : Continuous W) (c₃ : Continuous M₃)
    (h : Signed.mixedFlux a.μ (a.u δ) (fun x => Real.exp (δ * a.F x ^ 2)) (-W) M₁ 0 M₃) :
    a.tested p δ W = a.wedgeGrad p δ M₁ + a.wedgeHess p δ M₃ := by
  have hw : Continuous (fun x => Real.exp (δ * a.F x ^ 2)) :=
    (continuous_const.mul (a.contF.pow 2)).rexp
  have e := Signed.mixed_parts hp a.contU hw cw.neg continuous_zero c₃ h
  simp only [testPair, Pi.neg_apply, mul_neg, integral_neg, neg_neg, Pi.zero_apply,
    mul_zero, integral_zero, add_zero] at e
  rw [wedgeGrad, wedgeHess, a.tested_eq_testPair, a.tested_eq_testPair]
  unfold testPair
  rw [e, mul_add, mul_neg]

/-- Cauchy–Schwarz with the common second factor uᵖQ. Both component
energies are permitted to vanish. -/
private theorem wedge_gram {A Z : X → ℝ} {c : ℝ} (hp : 2 ≤ p) (ca : Continuous A)
    (ha : ∀ x, 0 ≤ A x) (cz : Continuous Z) (hc : 0 ≤ c) (hd : c ≤ 4*D)
    (hz : ∀ x, Z x ^ 2 ≤ A x * (c * (a.u δ x ^ p * a.Q x))) :
    (∫ x, Z x ∂a.μ)^2 ≤ 4 * (∫ x, A x ∂a.μ) * (D * a.first p δ a.Q) := by
  have h := integral_gram (μ := a.μ) (integrable ca)
    ((integrable ((pow_cont a.contU (by linarith : 0 ≤ p)).mul a.contQ)).const_mul (4*D))
    (integrable cz) ha
    (fun x => mul_nonneg (hc.trans hd)
      (mul_nonneg (Real.rpow_nonneg (a.u_nonneg x) _) (a.q_nonneg x)))
    (fun x => (hz x).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hd (mul_nonneg
        (Real.rpow_nonneg (a.u_nonneg x) _) (a.q_nonneg x))) (ha x)))
  rw [integral_const_mul] at h
  simp only [Pi.mul_apply] at h
  refine h.trans_eq ?_
  unfold first
  ring

/-- Gradient term in (4.163). G is |∂u|², so the integral of dirichlet
already contains one factor of p(p−1). -/
theorem wedgeGrad_sq (hp : 2 ≤ p) (cg : Continuous G) (hg : ∀ x, 0 ≤ G x)
    (c₁ : Continuous M₁) (h₁ : ∀ x, M₁ x ^ 2 ≤ a.g x ^ 2 * G x * a.Q x)
    (hd : p*(p-1) ≤ 4*D) :
    a.wedgeGrad p δ M₁ ^ 2 ≤
      4 * (∫ x, a.dirichlet p δ G x ∂a.μ) * (D * a.first p δ a.Q) := by
  have cp := pow_cont (a.contU (δ := δ)) (sub_nonneg.mpr hp)
  have cw : Continuous (fun x => Real.exp (δ * a.F x ^ 2)) :=
    (continuous_const.mul (a.contF.pow 2)).rexp
  have hc : 0 ≤ p*(p-1) := mul_nonneg (by linarith) (by linarith)
  rw [wedgeGrad, Signed.m₁, ← mul_assoc, ← integral_const_mul]
  refine a.wedge_gram hp ((continuous_const.mul cp).mul cg)
    (fun x => mul_nonneg (mul_nonneg hc (Real.rpow_nonneg (a.u_nonneg x) _)) (hg x))
    (continuous_const.mul (cp.mul (cw.mul c₁))) hc hd ?_
  intro x
  dsimp only [dirichlet]
  rw [mul_pow, mul_pow (a.u δ x ^ (p-2)), mul_pow (Real.exp _)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (h₁ x) (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _)).trans_eq ?_
  have he : a.u δ x ^ (p-2) * a.u δ x * a.u δ x = a.u δ x ^ p := by
    rw [← Real.rpow_add_one' (a.u_nonneg x) (by linarith : p-2+1 ≠ 0),
      ← Real.rpow_add_one' (a.u_nonneg x) (by linarith : p-2+1+1 ≠ 0),
      show p-2+1+1 = p by ring]
  rw [← he]
  unfold u
  ring

/-- Mixed Hessian contribution. The dimension enters only through
the pointwise bound for the trace part of the mixed contraction. -/
theorem wedgeHess_sq (hp : 2 ≤ p) (ch : Continuous H) (hh : ∀ x, 0 ≤ H x)
    (c₃ : Continuous M₃)
    (h₃ : ∀ x, M₃ x ^ 2 ≤ 2*(n+1:ℝ) * H x * a.g x * a.Q x)
    (hd : 2*p*(n+1:ℝ) ≤ 4*D) :
    a.wedgeHess p δ M₃ ^ 2 ≤ 4 * a.tested p δ H * (D * a.first p δ a.Q) := by
  have hp₀ : 0 ≤ p := by linarith
  have cm : Continuous (a.multiplier p δ) :=
    (continuous_const.mul (pow_cont a.contU (by linarith : 0 ≤ p-1))).mul
      (continuous_const.mul (a.contF.pow 2)).rexp
  rw [wedgeHess, neg_sq, tested, tested]
  refine a.wedge_gram hp (cm.mul ch)
    (fun x => mul_nonneg (mul_nonneg (mul_nonneg hp₀ (Real.rpow_nonneg (a.u_nonneg x) _))
      (Real.exp_pos _).le) (hh x)) (cm.mul c₃) (by positivity) hd ?_
  intro x
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left (h₃ x) (sq_nonneg _)).trans_eq ?_
  have he : a.u δ x ^ (p-1) * a.u δ x = a.u δ x ^ p := by
    rw [← Real.rpow_add_one' (a.u_nonneg x) (by linarith : p-1+1 ≠ 0), sub_add_cancel]
  rw [← he]
  unfold multiplier u
  ring

end PCF.ContinuationEstimates.Pressure.Slice
