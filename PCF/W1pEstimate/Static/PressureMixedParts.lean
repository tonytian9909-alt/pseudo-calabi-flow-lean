module

public import PCF.W1pEstimate.Static.PressureMixed
public import PCF.W1pEstimate.Static.PressureSigned
import Kahler.IntegralGram
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Integrating the signed mixed contractions

The positive mixed slot is ∂P ⊗ ∂̄P. Its derivative contributes −M₃,
whereas the derivative of log W contributes +M₂. The same calculation
covers both pressure tests, including the set U = 0.
-/
@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.Static.Pressure.Signed
open MeasureTheory Kahler

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {p α C Θ b : ℝ} {n : ℕ} {U W Q R G F₂ T M₁ M₂ M₃ : X → ℝ}

def m₁ (μ : Measure X) (p : ℝ) (U W M₁ : X → ℝ) : ℝ :=
  (p-1) * ∫ x, U x ^ (p-2) * (W x * M₁ x) ∂μ

variable [TopologicalSpace X]

/-- T = Q ΔF − Hess F(∂P,∂P). The sign convention agrees with
`MatrixCalculus.mixedCofactor` for the positive rank-one slot. -/
def mixedFlux (μ : Measure X) (U W T M₁ M₂ M₃ : X → ℝ) : Prop :=
  Green μ U (fun x => W x * (T x - M₃ x + M₂ x)) (fun x => W x * M₁ x)

variable [CompactSpace X] [BorelSpace X] [IsFiniteMeasure μ]

theorem mixed_parts (hp : 2 ≤ p) (cu : Continuous U) (cw : Continuous W)
    (ct : Continuous T) (c₂ : Continuous M₂) (c₃ : Continuous M₃)
    (h : mixedFlux μ U W T M₁ M₂ M₃) :
    -testPair μ p U W T = m₁ μ p U W M₁ + testPair μ p U W M₂ +
      -testPair μ p U W M₃ := by
  have e := Green.power h cu hp
  have ci := (pow_cont cu (by linarith : 0 ≤ p-1)).mul cw
  have i₁ := integrable (μ := μ) (ci.mul ct)
  have i₂ := integrable (μ := μ) (ci.mul c₂)
  have i₃ := integrable (μ := μ) (ci.mul c₃)
  simp only [← mul_assoc, mul_add, mul_sub] at e
  erw [integral_add (i₁.sub i₃) i₂, integral_sub i₁ i₃] at e
  simp only [Pi.mul_apply] at e
  unfold testPair m₁
  simp only [← mul_assoc]
  linarith only [e]

/-- This identity uses only p ≥ 2, and is valid at zeros even for p = 2. -/
private theorem step {u w q : ℝ} (hp : 2 ≤ p) (hu : 0 ≤ u) (hw : u = w*q) :
    u ^ (p-1) * (w*q) = u ^ p ∧ u ^ (p-2) * (w*q) = u ^ (p-1) := by
  rw [← hw, ← Real.rpow_add_one' hu (by linarith : p-1+1 ≠ 0),
    ← Real.rpow_add_one' hu (by linarith : p-2+1 ≠ 0), sub_add_cancel,
    show p-2+1 = p-1 by ring]
  exact ⟨rfl, rfl⟩

variable (s : Stokes μ p α C U W Q R)

theorem m₁_sq (hp : 2 ≤ p)
    (cg : Continuous G) (hg : ∀ x, 0 ≤ G x) (green : Green μ U (fun x => W x * s.L x) G)
    (cf : Continuous F₂) (hf : ∀ x, 0 ≤ F₂ x) (c₁ : Continuous M₁)
    (h₁ : ∀ x, M₁ x ^ 2 ≤ Q x ^ 2 * G x * F₂ x) (cost : p-1 ≤ b) :
    (m₁ μ p U W M₁)^2 ≤ s.grad * (b * first μ p U F₂) := by
  refine dirichlet_gram (c := 1) s hp cg hg green
    ((pow_cont s.cu (sub_nonneg.mpr hp)).mul (s.cw.mul c₁))
    ((pow_cont s.cu (by linarith : 0 ≤ p)).mul cf)
    (fun x => mul_nonneg (Real.rpow_nonneg (s.hu x) _) (hf x)) zero_le_one ?_ ?_
  · rw [mul_one, sq]
    exact mul_le_mul_of_nonneg_left cost (by linarith)
  intro x
  rw [mul_pow, mul_pow]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h₁ x)
    (sq_nonneg _)) (sq_nonneg _)).trans_eq ?_
  obtain ⟨e, e'⟩ := step hp (s.hu x) (s.weight x)
  rw [← e, ← e']
  ring

include s in
/-- No Uᵖ Q loss is needed, so D may be zero in NearTest. -/
theorem m₂_sq (hp : 2 ≤ p) (cf : Continuous F₂) (hf : ∀ x, 0 ≤ F₂ x)
    (c₂ : Continuous M₂) (hΘ : 0 ≤ Θ)
    (h₂ : ∀ x, M₂ x ^ 2 ≤ 4 * Θ * Q x ^ 2 * R x * F₂ x) :
    (testPair μ p U W M₂)^2 ≤ 4 * Θ * first μ p U R * first μ p U F₂ := by
  have cp := pow_cont s.cu (by linarith : 0 ≤ p)
  have h := integral_gram (μ := μ)
    ((integrable (cp.mul s.cr)).const_mul (4*Θ)) (integrable (cp.mul cf))
    (integrable (((pow_cont s.cu (by linarith : 0 ≤ p-1)).mul s.cw).mul c₂))
    (fun x => mul_nonneg (by positivity)
      (mul_nonneg (Real.rpow_nonneg (s.hu x) _) (s.hr x)))
    (fun x => mul_nonneg (Real.rpow_nonneg (s.hu x) _) (hf x)) (fun x => by
      dsimp
      rw [mul_pow]
      refine (mul_le_mul_of_nonneg_left (h₂ x) (sq_nonneg _)).trans_eq ?_
      rw [← (step hp (s.hu x) (s.weight x)).1]
      ring)
  rw [integral_const_mul] at h
  exact h

theorem m₃_sq (hp : 2 ≤ p) (cf : Continuous F₂) (hf : ∀ x, 0 ≤ F₂ x)
    (c₃ : Continuous M₃)
    (h₃ : ∀ x, M₃ x ^ 2 ≤ 2 * (n+1 : ℝ) * s.H x * Q x * F₂ x)
    (cost : 2 * (n+1 : ℝ) ≤ b) :
    (-testPair μ p U W M₃)^2 ≤ s.hess * (b * first μ p U F₂) := by
  have ci := (pow_cont s.cu (by linarith : 0 ≤ p-1)).mul s.cw
  have hb : 0 ≤ b := le_trans (by positivity) cost
  have h := integral_gram (μ := μ) (integrable (ci.mul s.ch))
    ((integrable ((pow_cont s.cu (by linarith : 0 ≤ p)).mul cf)).const_mul b)
    (integrable (ci.mul c₃))
    (fun x => mul_nonneg (mul_nonneg (Real.rpow_nonneg (s.hu x) _) (s.hw x)) (s.hh x))
    (fun x => mul_nonneg hb (mul_nonneg (Real.rpow_nonneg (s.hu x) _) (hf x)))
    (fun x => by
      dsimp
      rw [mul_pow]
      have bound := (h₃ x).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right cost (s.hh x)) (s.hq x)) (hf x))
      refine (mul_le_mul_of_nonneg_left bound (sq_nonneg _)).trans_eq ?_
      rw [← (step hp (s.hu x) (s.weight x)).1]
      ring)
  rw [integral_const_mul] at h
  rw [neg_sq]
  exact h

end PCF.ContinuationEstimates.Static.Pressure.Signed
