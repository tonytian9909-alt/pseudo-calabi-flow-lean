module

public import Kahler.Sobolev.Sobolev
public import PCF.W1pEstimate.Evolution.SmallStatic
import Mathlib.Tactic.Linarith

/-! # Interior Sobolev control in the moving metric

Cheng–Tian §4.2. Interior W¹ᵠ control in the moving metric.

The zeroth order part uses (4.174) directly. The gradient bound comes
from the time-weighted test and holds uniformly on every interior window.
Here gradF must be identified with the moving gradient length by geometry.
-/

@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.SmallF
open MeasureTheory Set

variable {p q ε T : ℝ}
section
variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [CompactSpace X] [BorelSpace X]
variable {c : Constants p} {σ : ℝ → Slice X}

def Constants.sobolevBound (c : Constants p) (T ε q : ℝ) : ℝ :=
  (c.V * c.δ ^ q) ^ q⁻¹ + c.interior T ε q

/-- The sum of the Lᵠ norms, for every q in (0, 2p]. -/
theorem Evolution.sobolev (h : Evolution c σ T) (hf : SmallOn σ T c.δ)
    (hq : 0 < q) (hqp : q ≤ 2*p) (he : 0 < ε) (t : ℝ) (ht : t ∈ Ico ε T) :
    Kahler.sobolev (σ t).μ q (σ t).F (σ t).gradF ≤ c.sobolevBound T ε q := by
  let := (σ t).finite
  have ht' : t ∈ Ioo 0 T := ⟨he.trans_le ht.1, ht.2⟩
  exact Kahler.sobolev_le hq c.δ_pos.le (σ t).contF (hf t ⟨ht'.1.le, ht.2⟩)
    (h.on_slice hf ht').volume (h.lower hf hq hqp he t ht)

/-- (4.212) in density form. The gradient is still the moving one.
To read this as an integral against ω₀ⁿ use ω₀ⁿ = exp(−F) ωφⁿ. -/
theorem Evolution.background (h : Evolution c σ T) (hf : SmallOn σ T c.δ)
    (t : ℝ) (ht : t ∈ Ioo 0 T) :
    t ^ (p+1) * (∫ x, Real.exp (-(σ t).F x) * (σ t).gradF x ^ (2*p) ∂(σ t).μ) ≤
      Real.exp c.δ * (T * c.bound T) := by
  have hp := c.pos
  have hq : 0 ≤ 2*p := by positivity
  have hi := (σ t).integrable_power (σ t).contGradF hq
  have hw := (σ t).integrable ((σ t).contF.neg.rexp.mul
    ((σ t).contGradF.rpow_const fun _ => Or.inr hq))
  have hle := integral_mono hw (hi.const_mul (Real.exp c.δ)) (fun x =>
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      ((neg_le_abs _).trans (hf t ⟨ht.1.le, ht.2⟩ x)))
      (Real.rpow_nonneg ((σ t).gradF_nonneg x) _))
  rw [integral_const_mul] at hle
  refine (mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg ht.1.le _)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h.weighted_moment_bound hf t ht) (Real.exp_pos _).le

/-- Theorem 4.4 together with the zeroth order term. -/
theorem interior_sobolev (c : Constants p) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ T ε : ℝ, 0 < ε → ε < T → ∃ B : ℝ,
      ∀ σ : ℝ → Slice X, Evolution c σ T → SmallOn σ T δ →
      ∀ t ∈ Ico ε T, Kahler.sobolev (σ t).μ p (σ t).F (σ t).gradF ≤ B := by
  refine ⟨c.δ, c.δ_pos, fun T ε he _ => ⟨c.sobolevBound T ε p, ?_⟩⟩
  intro σ h hf
  exact h.sobolev hf c.pos (by linarith only [c.pos]) he

end

/-- Combined result from the earlier elliptic and parabolic testing data.
The auxiliary exponent p can be chosen independently of q subject to q ≤ 2p. -/
theorem sobolev_of_stokes {X : Type*} [MeasurableSpace X] [MetricSpace X]
    [CompactSpace X] [BorelSpace X] {b : StaticData p} {σ : ℝ → Slice X}
    (hc : ContinuousOn (fun t => (σ t).moment b.constants.K p) (Ico 0 T))
    (hs : ∀ t ∈ Ioo 0 T, (∀ x, |(σ t).F x| ≤ 1) → Nonempty (SliceTests b (σ t)))
    (hd : ∀ t ∈ Ioo 0 T, (∀ x, |(σ t).F x| ≤ b.constants.δ) →
      ∃ d, HasDerivAt (fun r => (σ r).moment b.constants.K p) d t ∧
        Nonempty ((σ t).Stokes p b.constants.K b.C b.constants.δ d))
    (hf : SmallOn σ T b.constants.δ) (hq : 0 < q) (hqp : q ≤ 2*p) (he : 0 < ε) :
    ∀ t ∈ Ico ε T, Kahler.sobolev (σ t).μ q (σ t).F (σ t).gradF ≤
      b.constants.sobolevBound T ε q :=
  (Evolution.of_stokes hc hs hd).sobolev hf hq hqp he

end PCF.ContinuationEstimates.SmallF
