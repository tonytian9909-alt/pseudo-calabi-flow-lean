module

public import PCF.W1pEstimate.Static.PressureBochner
import Mathlib.Tactic.Linarith

/-!
# From signed pairings to the two elliptic pressure tests

The Bochner bound is applied before integrating. The remaining geometric
inputs are Stokes, the decomposition of the signed remainder by parts,
and bounds on the pairings by products of quadratic forms. The coefficients
in those products specify what is required of the constants A, B and D.
-/

@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.Static.Pressure
open MeasureTheory

private theorem split_pair {a x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : a^2 ≤ 4*x*y) : a ≤ x+y := by
  have h := complete (a := -a/2) hx hy (by linarith only [ha])
  linarith only [h]

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
  {μ : Measure X} {p α K S A B D V δ : ℝ} {U W Q R F₂ : X → ℝ}

/-- L = ΔU / W, H = |∂∂̄P|². The pointwise bound is the output of
Bochner.near or Bochner.bounded. Only the sign of −∫ Uᵖ⁻¹ ΔU is needed
from Stokes at this stage. -/
structure Stokes (μ : Measure X) (p α A : ℝ) (U W Q R : X → ℝ) where
  L : X → ℝ
  H : X → ℝ
  J : X → ℝ
  cu : Continuous U
  cw : Continuous W
  cq : Continuous Q
  cr : Continuous R
  cl : Continuous L
  ch : Continuous H
  cj : Continuous J
  hw : ∀ x, 0 ≤ W x
  hq : ∀ x, 0 ≤ Q x
  hr : ∀ x, 0 ≤ R x
  hh : ∀ x, 0 ≤ H x
  weight : ∀ x, U x = W x * Q x
  pointwise : ∀ x, α * Q x ^ 2 + 3/4 * H x + J x - A * R x * Q x ≤ L x
  stokes : 0 ≤ -testPair μ p U W L

namespace Stokes
variable (s : Stokes μ p α A U W Q R)

def grad : ℝ := -testPair μ p U W s.L
def hess : ℝ := testPair μ p U W s.H
def remainder : ℝ := -testPair μ p U W s.J

include s in
theorem hu (x : X) : 0 ≤ U x := by
  rw [s.weight]
  exact mul_nonneg (s.hw x) (s.hq x)

theorem hess_nonneg : 0 ≤ s.hess :=
  integral_nonneg fun x => mul_nonneg (mul_nonneg (Real.rpow_nonneg (s.hu x) _)
    (s.hw x)) (s.hh x)

theorem integrated [CompactSpace X] [BorelSpace X] [IsFiniteMeasure μ] (hp : 1 < p) :
    s.grad ≤ -α * first μ p U Q - 3/4*s.hess + A * first μ p U R + s.remainder := by
  unfold grad hess remainder
  rw [← sub_eq_add_neg]
  exact integrate_bochner hp s.cu s.cw s.cq s.cr s.ch s.cj s.cl s.hu s.hw s.weight s.pointwise

end Stokes

variable [CompactSpace X] [BorelSpace X] [IsFiniteMeasure μ]

/-- (4.135)–(4.143). j₁ pairs ∇U with ∇P ΔP, j₂ contains the remaining
two terms of (4.135), and l comes from (4.136). The three m terms are
the three summands of (4.137). The signed bounds suffice, even for the
weight derivative m₂ whose sign is unknown. -/
theorem NearTest.of_parts (hp : 1 < p) (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hf : ∀ x, 0 ≤ F₂ x)
    (s : Stokes μ p (3*K/2 - 16*K^2*S^2) A U W Q R)
    {j₁ j₂ l m₁ m₂ m₃ : ℝ}
    (parts : s.remainder = j₁ + j₂ + l + m₁ + m₂ + m₃)
    (hj₁ : j₁^2 ≤ s.grad * (A/8 * second μ p U W R))
    (hj₂ : j₂ ≤ A * first μ p U R + A/2 * second μ p U W R)
    (hl : l^2 ≤ s.grad * (B/4 * first μ p U F₂))
    (hm₁ : m₁^2 ≤ s.grad * (B/12 * first μ p U F₂))
    (hm₂ : m₂^2 ≤ 4 * (B/3 * first μ p U F₂) *
      (D*K^2*S^2 * first μ p U Q + A * first μ p U R))
    (hm₃ : m₃^2 ≤ s.hess * (B/6 * first μ p U F₂)) :
    NearTest μ p K S A B D U W Q R F₂ := by
  have hr := first_nonneg (μ := μ) (p := p) s.hu s.hr
  have hq := first_nonneg (μ := μ) (p := p) s.hu s.hq
  have ht := second_nonneg (μ := μ) (p := p) (R := R) s.hu s.hw
  have hF := first_nonneg (μ := μ) (p := p) s.hu hf
  have g : 0 ≤ s.grad := s.stokes
  have e := s.hess_nonneg
  have g₀ : 0 ≤ s.grad/16 := by positivity
  refine ⟨s.grad, s.hess, j₁+j₂, l, m₁+m₂+m₃, g, e, ?_, ?_, ?_, ?_⟩
  · linarith only [s.integrated hp, parts]
  · have hb := split_pair (a := j₁) g₀ (by positivity : 0 ≤ A/2 * second μ p U W R)
      (by linarith only [hj₁])
    linarith only [hb, hj₂]
  · exact split_pair g₀ (by positivity) (by linarith only [hl])
  · have b₀ : 0 ≤ B/3 * first μ p U F₂ := by positivity
    have h₁ := split_pair (a := m₁) g₀ b₀ (by linarith only [hm₁])
    have h₂ := split_pair b₀ (by positivity) hm₂
    have h₃ := split_pair (a := m₃) (by positivity : 0 ≤ s.hess/8) b₀ (by linarith only [hm₃])
    linarith only [h₁, h₂, h₃]

/-- (4.190)–(4.195). In the bounded case the weight derivative wedge
vanishes. After the ΔF cancellation in (4.194), the three remaining
terms are a gradient pairing, a trace error and a Hessian pairing. -/
theorem BoundedTest.of_parts (hp : 1 < p) (hA : 0 ≤ A) (hδ : 0 ≤ δ)
    (hV : 0 ≤ V) (hf : ∀ x, 0 ≤ F₂ x)
    (s : Stokes μ p (2*δ - 16*δ^2*V^2) (A + A*(δ*V)) U W Q R)
    {j₁ j₂ l₁ l₂ l₃ : ℝ}
    (parts : s.remainder = j₁ + j₂ + l₁ + l₂ + l₃)
    (hj₁ : j₁^2 ≤ s.grad * (A/8 * second μ p U W R))
    (hj₂ : j₂ ≤ A*(δ*V) * first μ p U R + A/2 * second μ p U W R)
    (hl₁ : l₁^2 ≤ s.grad * (A/8 * first μ p U F₂))
    (hl₂ : l₂ ≤ A * (first μ p U R + mixed μ p U W R F₂))
    (hl₃ : l₃^2 ≤ s.hess * (A/8 * first μ p U F₂)) :
    BoundedTest μ p δ V A U W Q R F₂ := by
  have ht := second_nonneg (μ := μ) (p := p) (R := R) s.hu s.hw
  have hF := first_nonneg (μ := μ) (p := p) s.hu hf
  have g : 0 ≤ s.grad := s.stokes
  have e := s.hess_nonneg
  have g₀ : 0 ≤ s.grad/16 := by positivity
  refine ⟨s.grad, s.hess, j₁+j₂, l₁+l₂+l₃, g, e, ?_, ?_, ?_⟩
  · linarith only [s.integrated hp, parts, mul_nonneg (mul_nonneg hA (mul_nonneg hδ hV)) ht]
  · have hb := split_pair (a := j₁) g₀ (by positivity : 0 ≤ A/2 * second μ p U W R)
      (by linarith only [hj₁])
    linarith only [hb, hj₂]
  · have b₀ : 0 ≤ A/2 * first μ p U F₂ := by positivity
    have h₁ := split_pair (a := l₁) g₀ b₀ (by linarith only [hl₁])
    have h₃ := split_pair (a := l₃) (by positivity : 0 ≤ s.hess/16) b₀ (by linarith only [hl₃])
    linarith only [h₁, hl₂, h₃]

end PCF.ContinuationEstimates.Static.Pressure
