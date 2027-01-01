module

public import Kahler.QuadraticAbsorption

public import PCF.W1pEstimate.Static.PressureTests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Spatial Bochner test for the pressure

Cheng–Tian, (4.122)–(4.134) and (4.178)–(4.189). We work with the scalar
contractions at a point. PressureFrame constructs the Bochner
input from derivatives in a frame and a curvature commutator. A separate integral argument tests the result
against Uᵖ⁻¹ W, where U = WQ and Q = |∇P|².
-/

@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.Static.Pressure
open MeasureTheory

section Pointwise

variable {K S Q H G z d J L R C M N : ℝ}

/-- Scalar square completion for any real contraction of two tensors. -/
theorem complete {x y a : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : a^2 ≤ x*y) :
    0 ≤ x + 2*a + y := by
  have h := Kahler.complete_square zero_lt_one hx hy (z := -a) (by simpa using ha)
  linarith only [h]

/-- Inputs before completing the two squares. z = P−a, G = |∇z|², d = Δz,
L = exp(−Kz²) ΔU, H = |∂∂̄P|² and I is the pure Hessian square.
The signed remainder J contains 2∇P·∇ΔP and both F terms in (4.130).
The lower bound on the background Ricci term has cost C R Q. -/
def Bochner (K z G d Q H R C J L : ℝ) : Prop :=
  ∃ I a b : ℝ, 0 ≤ I ∧ 0 ≤ H ∧
    a^2 ≤ (4*K^2*z^2*G*Q) * I ∧ b^2 ≤ (4*K^2*z^2*G*Q) * H ∧
    (2*K*G + 2*K*z*d + 4*K^2*z^2*G)*Q + I + H + 2*a + 2*b + J - C*R*Q ≤ L

/-- (4.125)–(4.127), (4.181)–(4.183) with |z| ≤ S. -/
theorem Bochner.squares (h : Bochner K z G d Q H R C J L)
    (hg : 0 ≤ G) (hq : 0 ≤ Q) (hz : |z| ≤ S) :
    (2*K - 16*K^2*S^2)*G*Q + 2*K*z*d*Q + 3/4*H + J - C*R*Q ≤ L := by
  obtain ⟨I, a, b, hi, hh, ha, hb, hl⟩ := h
  have hm : 0 ≤ 4*K^2*z^2*G*Q := by positivity
  have h := Kahler.hessian_absorption (by norm_num : (0:ℝ) < 1/4) hm hi hh ha hb
  have hz₂ : z^2 ≤ S^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hz 2
  linarith only [h, hl, mul_le_mul_of_nonneg_left hz₂
    (by positivity : 0 ≤ K^2 * G * Q)]

private theorem laplacian_term (hk : 0 ≤ K) (hq : 0 ≤ Q)
    (hz : |z| ≤ S) (hd : |d| ≤ N*R) :
    -(2*K*S*N)*R*Q ≤ 2*K*z*d*Q := by
  have h := neg_le_of_abs_le (show |z*d| ≤ S*(N*R) by
    rw [abs_mul]
    exact mul_le_mul hz hd (abs_nonneg _) ((abs_nonneg _).trans hz))
  linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg hk hq)]

/-- Safe form of the replacement made in (4.128). The square of the
moving gradient of the mollification costs M R, with M of order r⁻².
The loss of a quarter avoids requiring a full leading coefficient in
|∇(P−a)|² ≥ |∇P|² − C/r². -/
theorem shifted_gradient {v t : ℝ} (hq : 0 ≤ Q) (hv : 0 ≤ v)
    (hpair : t^2 ≤ Q*v) (he : G = Q + v - 2*t) (hm : v ≤ M*R) :
    3/4*Q - 3*M*R ≤ G := by
  have h := complete (x := Q/4) (y := 4*v) (a := -t)
    (by positivity) (by positivity) (by linarith only [hpair])
  linarith only [h, he, hm]

/-- The near-pressure lower bound with all scale losses in the trace term. -/
theorem Bochner.near (h : Bochner K z G d Q H R C J L)
    (hk : 0 ≤ K) (hg : 0 ≤ G) (hq : 0 ≤ Q) (hz : |z| ≤ S)
    (hd : |d| ≤ N*R) (hm : 0 ≤ M*R) (hgrad : 3/4*Q - 3*M*R ≤ G)
    (hsmall : K*S^2 ≤ 1/16) :
    (3*K/2 - 16*K^2*S^2)*Q^2 + 3/4*H + J - (C + 6*K*M + 2*K*S*N)*R*Q ≤ L := by
  have ht : 0 ≤ 2*K - 16*K^2*S^2 := by
    linarith only [hk, mul_le_mul_of_nonneg_left hsmall hk]
  have hc := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgrad ht) hq
  linarith only [h.squares hg hq hz, laplacian_term hk hq hz hd, hc,
    mul_nonneg (by positivity : 0 ≤ K^2*S^2*Q) hm,
    (by positivity : 0 ≤ K^2*S^2*Q^2)]

/-- The bounded-pressure lower bound. The factor Q in (4.183) is kept
when applying (4.184), producing the corresponding Uᵖ R term. -/
theorem Bochner.bounded (h : Bochner K z Q d Q H R C J L) (hk : 0 ≤ K)
    (hq : 0 ≤ Q) (hz : |z| ≤ S) (hd : |d| ≤ N*R) :
    (2*K - 16*K^2*S^2)*Q^2 + 3/4*H + J - (C + 2*K*S*N)*R*Q ≤ L := by
  linarith only [h.squares hq hq hz, laplacian_term hk hq hz hd]

end Pointwise

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [CompactSpace X]
  [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {p α A : ℝ} {U W Q R H J L : X → ℝ}

/-- The common factor in the Hessian and signed integration-by-parts terms. -/
def testPair (μ : Measure X) (p : ℝ) (U W f : X → ℝ) : ℝ :=
  ∫ x, (U x) ^ (p-1) * W x * f x ∂μ

/-- The pointwise Bochner inequalities give the first test inequality
in each branch. Stokes identifies −testPair L with the nonnegative
gradient energy, and −testPair J with the remaining signed terms. -/
theorem integrate_bochner (hp : 1 < p) (cu : Continuous U) (cw : Continuous W)
    (cq : Continuous Q) (cr : Continuous R) (ch : Continuous H)
    (cj : Continuous J) (cl : Continuous L)
    (hu : ∀ x, 0 ≤ U x) (hw : ∀ x, 0 ≤ W x) (he : ∀ x, U x = W x * Q x)
    (h : ∀ x, α * Q x ^ 2 + 3/4 * H x + J x - A * R x * Q x ≤ L x) :
    -testPair μ p U W L ≤ -α * first μ p U Q - 3/4 * testPair μ p U W H +
      A * first μ p U R - testPair μ p U W J := by
  have c₁ := pow_cont cu (by linarith : 0 ≤ p)
  have c₂ := (pow_cont cu (sub_nonneg.mpr hp.le)).mul cw
  have iq : Integrable (fun x => U x ^ p * Q x) μ := integrable (c₁.mul cq)
  have ir : Integrable (fun x => U x ^ p * R x) μ := integrable (c₁.mul cr)
  have ih : Integrable (fun x => U x ^ (p-1) * W x * H x) μ := integrable (c₂.mul ch)
  have ij : Integrable (fun x => U x ^ (p-1) * W x * J x) μ := integrable (c₂.mul cj)
  have il : Integrable (fun x => U x ^ (p-1) * W x * L x) μ := integrable (c₂.mul cl)
  have h₁ := iq.const_mul α
  have h₂ := ih.const_mul (3/4)
  have h₃ := ir.const_mul A
  have hint := integral_mono (((h₁.add h₂).add ij).sub h₃) il
  rw [integral_sub' ((h₁.add h₂).add ij) h₃, integral_add' (h₁.add h₂) ij, integral_add' h₁ h₂,
    integral_const_mul, integral_const_mul, integral_const_mul] at hint
  suffices α * first μ p U Q + 3/4 * testPair μ p U W H + testPair μ p U W J -
      A * first μ p U R ≤ testPair μ p U W L by linarith
  apply hint
  intro x
  simp only [Pi.add_apply, Pi.sub_apply]
  have hu' : U x ^ p = U x ^ (p-1) * (W x * Q x) := by
    rw [← he, ← Real.rpow_add_one' (hu x) (by linarith : p-1+1 ≠ 0), sub_add_cancel]
  rw [hu']
  linarith only [mul_le_mul_of_nonneg_left (h x)
    (mul_nonneg (Real.rpow_nonneg (hu x) (p-1)) (hw x))]

end PCF.ContinuationEstimates.Static.Pressure
