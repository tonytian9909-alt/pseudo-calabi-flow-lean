module

public import Kahler.Softplus
public import Kahler.IntegrationByParts
public import Kahler.Moment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Energy of smooth powers of a subsolution

Use the test h^(p−1) h' with h(t)=1+log(1+exp(t)). The lower bound
on its derivative retains the entire factor (h')². Thus no estimate
of the gradient on the negative part of the subsolution is needed.
-/
@[expose] public section
noncomputable section
namespace Kahler.Moser
open MeasureTheory

def softPower (p t : ℝ) := soft t ^ (p/2)
def softSlope (p t : ℝ) := dsoft t * (p/2) * soft t ^ (p/2-1)

theorem softPower_hasDerivAt (p t : ℝ) :
    HasDerivAt (softPower p) (softSlope p t) t :=
  (hasDerivAt_soft t).rpow_const (Or.inl (soft_pos t).ne')

theorem continuous_softSlope (p : ℝ) : Continuous (softSlope p) :=
  (continuous_dsoft.mul continuous_const).mul (continuous_soft.rpow_const fun t =>
    .inl (soft_pos t).ne')

theorem softSlope_sq_le {p : ℝ} (hp : 2 ≤ p) (t : ℝ) :
    softSlope p t ^ 2 ≤ p*((p-1)*soft t^(p-2)*dsoft t^2) := by
  rw [softSlope, mul_pow, mul_pow, ← Real.rpow_mul_natCast (soft_pos t).le,
    Nat.cast_ofNat, show (p/2-1)*2 = p-2 by ring]
  have h : (p/2)^2 ≤ p*(p-1) := by nlinarith
  have a := mul_le_mul_of_nonneg_right h
    (mul_nonneg (Real.rpow_nonneg (soft_pos t).le (p-2)) (sq_nonneg (dsoft t)))
  linarith only [a]

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [CompactSpace X]
  [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {f L q : X → ℝ} {A p : ℝ}

/-- This tests the original function, so no Laplacian formula for
the nonlinear soft positive part is assumed. -/
theorem soft_energy (hp : 2 ≤ p) (ha : 0 ≤ A)
    (cf : Continuous f) (cl : Continuous L) (cq : Continuous q)
    (hq : ∀ x, 0 ≤ q x) (hl : ∀ x, -A ≤ L x) (parts : Green μ f L q) :
    (∫ x, softSlope p (f x)^2 * q x ∂μ) ≤ A*p*moment μ (p-1) (soft ∘ f) := by
  obtain ⟨g, dg, hg, c, nn, g₀, g₁⟩ := soft_test p hp
  have pp : 0 ≤ p := by linarith
  have cg : Continuous g := continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt
  have h := parts g dg (fun x => hg _) (c.comp cf)
  have i {v : X → ℝ} (cv : Continuous v) : Integrable v μ :=
    cv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have lo := integral_mono
    ((integrable_pow (μ := μ) (continuous_soft.comp cf) (by linarith : 0 ≤ p-1)).const_mul (-A))
    (i ((cg.comp cf).mul cl)) (fun x =>
      show -A * soft (f x) ^ (p-1) ≤ g (f x) * L x from
        (mul_le_mul_of_nonpos_left (g₀ (f x)) (neg_nonpos.mpr ha)).trans
          ((mul_le_mul_of_nonneg_right (hl x) (nn (f x))).trans_eq (mul_comm _ _)))
  change (∫ x, -A * (soft ∘ f) x ^ (p-1) ∂μ) ≤ ∫ x, g (f x) * L x ∂μ at lo
  rw [integral_const_mul, h, neg_mul, neg_le_neg_iff] at lo
  have hi := integral_mono
    (i ((((continuous_softSlope p).comp cf).pow 2).mul cq))
    ((i ((c.comp cf).mul cq)).const_mul p) (fun x =>
      show softSlope p (f x) ^ 2 * q x ≤ p*(dg (f x)*q x) from
        (mul_le_mul_of_nonneg_right ((softSlope_sq_le hp _).trans
          (mul_le_mul_of_nonneg_left (g₁ _) pp)) (hq x)).trans_eq (mul_assoc _ _ _))
  simp only [Pi.mul_apply, Function.comp_apply, integral_const_mul] at hi
  exact hi.trans ((mul_le_mul_of_nonneg_left lo pp).trans_eq (by unfold moment; ring))

end Kahler.Moser
