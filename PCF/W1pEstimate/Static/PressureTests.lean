module

public import PCF.W1pEstimate.Static.PressureYoung
import Mathlib.Tactic.Linarith

/-!
# Testing the elliptic equation for the pressure

Cheng–Tian, arXiv:2603.19405v1, pp. 29–34 and 40–44. The notation is
Q = |∇_φ P|², R = 1 + tr_φ ω₀, F₂ = |∇_φ F|², W = exp(κZ²), U = WQ.
All measures here are spatial. There is no time derivative in either test.

The two predicates below specify the geometric inequalities still needed,
after dividing by p. G denotes (p−1) times the integral of Uᵖ⁻² |∇U|²
and H the integral of Uᵖ⁻¹ W |∂∂̄P|². Only their signs are used. PressureFrame derives the local Bochner bound given the geometric
commutator. PressureIntegration proves the sign also for 1 < p < 2
at zeros of U. The signed curvature terms need separate tests.
-/

@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.Static.Pressure
open MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {p K S A B D V δ η : ℝ} {U W Q R F₂ : X → ℝ}

/-- (4.134) and the three estimates (4.141)–(4.143). The trace costs A
may include K, the mollification scale and its derivative bounds. The
gradient cost B and the loss D are chosen independently of that scale.
The test keeps the Uᵖ factor in the last term of (4.143) as in the
preceding computation, the ∇U term in (4.142), and the Uᵖ⁻¹ W R²
term of (4.141) throughout the absorption. We allow a 1/4 loss on the
leading 2K when replacing ∇(P−a) by ∇P, with derivative cost in A. -/
def NearTest (μ : Measure X) (p K S A B D : ℝ) (U W Q R F₂ : X → ℝ) : Prop :=
  ∃ G H J L M : ℝ, 0 ≤ G ∧ 0 ≤ H ∧
    G ≤ -(3*K/2 - 16*K^2*S^2) * first μ p U Q - 3/4 * H +
      A * first μ p U R + J + L + M ∧
    J ≤ G/16 + A * (first μ p U R + second μ p U W R) ∧
    L ≤ G/16 + B * first μ p U F₂ ∧
    M ≤ G/16 + H/8 + B * first μ p U F₂ +
      D*K^2*S^2 * first μ p U Q + A * first μ p U R

/-- (4.189), (4.190)–(4.193) and (4.195). J comes from ∇P · ∇ΔP.
The two F terms combine in L by the cancellation in (4.194). The
weight-derivative errors are retained, with coefficient δV. This test
does not require smallness of F. -/
def BoundedTest (μ : Measure X) (p δ V A : ℝ) (U W Q R F₂ : X → ℝ) : Prop :=
  ∃ G H J L : ℝ, 0 ≤ G ∧ 0 ≤ H ∧
    G ≤ -(2*δ - 16*δ^2*V^2) * first μ p U Q - 3/4 * H +
      A * first μ p U R + A*(δ*V) * (first μ p U R + second μ p U W R) + J + L ∧
    J ≤ G/16 + A * second μ p U W R + A*(δ*V) * first μ p U R ∧
    L ≤ G/16 + H/16 + A * (first μ p U R + first μ p U F₂ + mixed μ p U W R F₂)

/-- Common form of (4.146) and (4.198) before Young absorption. -/
def Reduced (μ : Measure X) (p K A B : ℝ) (U W Q R F₂ : X → ℝ) : Prop :=
  K * first μ p U Q ≤
    A * (first μ p U R + second μ p U W R) + B * (first μ p U F₂ + second μ p U W F₂)

theorem first_nonneg (hu : ∀ x, 0 ≤ U x) (hq : ∀ x, 0 ≤ Q x) : 0 ≤ first μ p U Q :=
  integral_nonneg fun x => mul_nonneg (Real.rpow_nonneg (hu x) _) (hq x)

theorem second_nonneg (hu : ∀ x, 0 ≤ U x) (hw : ∀ x, 0 ≤ W x) :
    0 ≤ second μ p U W R :=
  integral_nonneg fun x => mul_nonneg (mul_nonneg (Real.rpow_nonneg (hu x) _)
    (hw x)) (sq_nonneg _)

/-- Combine the three integration-by-parts bounds, then use (4.145).
The coefficient of F₂ after this step only involves B. -/
theorem NearTest.reduce (h : NearTest μ p K S A B D U W Q R F₂)
    (hu : ∀ x, 0 ≤ U x) (hw : ∀ x, 0 ≤ W x) (hq : ∀ x, 0 ≤ Q x)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hs : 3*K/2 ≤ 2*K - (16+D)*K^2*S^2) :
    Reduced μ p K (3*A) (2*B) U W Q R F₂ := by
  obtain ⟨G, H, J, L, M, hg, hh, h₀, h₁, h₂, h₃⟩ := h
  have hmain : K ≤ 3*K/2 - (16+D)*K^2*S^2 := by linarith
  unfold Reduced
  linarith only [hg, hh, h₀, h₁, h₂, h₃,
    mul_le_mul_of_nonneg_right hmain (first_nonneg (μ := μ) (p := p) hu hq),
    mul_nonneg hA (second_nonneg (μ := μ) (p := p) (R := R) hu hw),
    mul_nonneg hB (second_nonneg (μ := μ) (p := p) (R := F₂) hu hw)]

variable [TopologicalSpace X] [CompactSpace X] [BorelSpace X] [IsFiniteMeasure μ]

/-- Absorb the δ²V² loss and both δV terms in the bounded-pressure branch.
The mixed term of (4.195) is split between R² and F₂². -/
theorem BoundedTest.reduce (h : BoundedTest μ p δ V A U W Q R F₂)
    (hp : 1 < p) (hA : 0 ≤ A) (hδ : 0 < δ) (h₁ : δ*V ≤ 1) (h₂ : 16*δ*V^2 ≤ 1)
    (cu : Continuous U) (cw : Continuous W) (cr : Continuous R) (cf : Continuous F₂)
    (hu : ∀ x, 0 ≤ U x) (hw : ∀ x, 0 ≤ W x) (hq : ∀ x, 0 ≤ Q x)
    (hr : ∀ x, 0 ≤ R x) (hf : ∀ x, 0 ≤ F₂ x) :
    Reduced μ p δ (4*A) (4*A) U W Q R F₂ := by
  obtain ⟨G, H, J, L, hg, hh, h₀, hj, hl⟩ := h
  have hmain : δ ≤ 2*δ - 16*δ^2*V^2 := by
    linarith only [mul_le_mul_of_nonneg_left h₂ hδ.le]
  have hAδ : A*(δ*V) ≤ A := mul_le_of_le_one_right hA h₁
  have ha := first_nonneg (μ := μ) (p := p) hu hr
  have hb := second_nonneg (μ := μ) (p := p) (R := R) hu hw
  have hc := first_nonneg (μ := μ) (p := p) hu hf
  have hd := second_nonneg (μ := μ) (p := p) (R := F₂) hu hw
  have he := mixed_le (μ := μ) hp cu cw cr cf hu hw
  unfold Reduced
  linarith only [hg, hh, h₀, hj, hl, mul_le_mul_of_nonneg_right hmain
    (first_nonneg (μ := μ) (p := p) hu hq), mul_le_mul_of_nonneg_right hAδ ha,
    mul_le_mul_of_nonneg_right hAδ hb, mul_nonneg hA hb, mul_nonneg hA hc,
    mul_nonneg hA hd, mul_le_mul_of_nonneg_left he hA]

/-- U ≤ 2Q converts the good term Uᵖ Q into a multiple of Uᵖ⁺¹. -/
theorem moment_le_first (hp : 1 < p) (cu : Continuous U) (cq : Continuous Q)
    (hu : ∀ x, 0 ≤ U x) (hle : ∀ x, U x ≤ 2 * Q x) :
    moment μ (p + 1) U ≤ 2 * first μ p U Q := by
  unfold moment first
  rw [← integral_const_mul]
  have hi : Integrable (fun x => U x ^ p * Q x) μ :=
    integrable ((pow_cont cu (by linarith : 0 ≤ p)).mul cq)
  apply integral_mono (integrable_pow cu (by linarith : 0 ≤ p + 1)) (hi.const_mul 2)
  intro x
  change U x ^ (p + 1) ≤ 2 * (U x ^ p * Q x)
  rw [Real.rpow_add_one' (hu x) (by linarith : p + 1 ≠ 0)]
  linarith only [mul_le_mul_of_nonneg_left (hle x) (Real.rpow_nonneg (hu x) p)]

/-- Each application of Young consumes at most K/8 of the Uᵖ⁺¹ term. -/
theorem Reduced.absorb (h : Reduced μ p K A B U W Q R F₂)
    (hp : 1 < p) (hA : 0 ≤ A) (hB : 0 ≤ B) (hη : 0 < η) (hle : 8*η ≤ K)
    (cu : Continuous U) (cw : Continuous W) (cq : Continuous Q) (cr : Continuous R)
    (cf : Continuous F₂) (hu : ∀ x, 0 ≤ U x) (hq : ∀ x, 0 ≤ Q x)
    (hr : ∀ x, 0 ≤ R x) (hf : ∀ x, 0 ≤ F₂ x) (hw : ∀ x, W x ≤ 2)
    (hqu : ∀ x, Q x ≤ U x) (huq : ∀ x, U x ≤ 2 * Q x) :
    K * moment μ (p + 1) Q ≤ 4 * cost p A η * moment μ (p + 1) R +
      4 * cost p B η * moment μ (p + 1) F₂ := by
  have hK : 0 ≤ K := by linarith
  have hn := moment_nonneg μ (p + 1) hu
  have hm : moment μ (p + 1) Q ≤ moment μ (p + 1) U :=
    moment_mono (by linarith) cq cu hq hqu
  have hy₁ := integral_young (μ := μ) hp hA hη cu cw cr hu hr hw
  have hy₂ := integral_young (μ := μ) hp hB hη cu cw cf hu hf hw
  have hb := moment_le_first (μ := μ) hp cu cq hu huq
  unfold Reduced at h
  linarith only [h, hy₁, hy₂, mul_le_mul_of_nonneg_left hm hK,
    mul_le_mul_of_nonneg_left hb hK, mul_le_mul_of_nonneg_right hle hn]

end PCF.ContinuationEstimates.Static.Pressure
