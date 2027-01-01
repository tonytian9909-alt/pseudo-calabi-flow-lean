module

public import PCF.W1pEstimate.Evolution.PressureYoung
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coercivity and absorption on one time slice

Cheng–Tian (4.158)–(4.169), one time slice.

The analytic inputs are the signed integral estimates after integration by
parts, or their sum (4.164), and the static pressure estimate (4.121).
The coefficient of the leading term must stay positive. In particular the
numerical condition in (4.165) alone would not control the factor 16.
-/

@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.Pressure
open MeasureTheory

variable {B p δ C A K E : ℝ}

/-- Stronger smallness for the quadratic term in (4.165) and the large p
requirement (4.166). -/
structure Good (B p δ : ℝ) : Prop where
  positive : 0 < δ
  large : 1 < p
  small : 32 * δ * B ^ 2 ≤ 1
  reciprocal : 1 / (p - 1) ≤ δ

/-- The exponent is allowed to exceed any given threshold from the other
estimates. No choice of spatial modulus or tolerance has been made yet. -/
theorem exists_good (B p₀ : ℝ) : ∃ δ p : ℝ, p₀ < p ∧ Good B p δ := by
  let δ := 1 / (32 * B ^ 2 + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  let p := max p₀ (1 / δ) + 2
  have hp : 1 / δ + 1 < p := by unfold p; linarith [le_max_right p₀ (1 / δ)]
  have hp' : 1 < p := by linarith [show 0 < 1 / δ by positivity]
  refine ⟨δ, p, by unfold p; linarith [le_max_left p₀ (1 / δ)], hδ, hp', ?_, ?_⟩
  · have he : δ * (32 * B ^ 2 + 1) = 1 := div_mul_cancel₀ _ (by positivity)
    linarith only [he, hδ]
  · rw [div_le_iff₀ (by linarith : 0 < p-1)]
    exact (div_le_iff₀' hδ).mp (by linarith)

/-- Rate in (4.164), including the cost of the changing volume form. -/
def rate (p δ B : ℝ) : ℝ := p * (2*δ - 16*δ^2*B^2 - 1 / (2*(p-1)))

theorem Good.rate_lower (h : Good B p δ) : δ ≤ rate p δ B := by
  have he : 1 / (2*(p-1)) = 1 / (p-1) / 2 := by rw [div_mul_eq_div_div_swap]
  unfold rate
  apply (le_mul_of_one_le_left h.positive.le h.large.le).trans
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans h.large.le)
  linarith only [he, h.reciprocal, mul_le_mul_of_nonneg_left h.small h.positive.le]

/-- Lower coefficient after converting the last squared gradient into u. -/
def damping (δ B : ℝ) : ℝ := δ / Real.exp (δ * B ^ 2)

theorem Good.damping_pos (h : Good B p δ) : 0 < damping δ B :=
  div_pos h.positive (Real.exp_pos _)

/-- Choosing K in (4.169) only involves the coefficient A of the F moment
from (4.121). The additive cost E and trace coefficient can depend on K. -/
def threshold (p C δ B A : ℝ) : ℝ :=
  max 2 (cost p C (damping δ B) * A / (damping δ B / 4))

theorem threshold_two : 2 ≤ threshold p C δ B A := le_max_left _ _

/-- Algebraic absorption in (4.168). We use (4.121) with K on the left.
If it is stated with K−1, substitute K−1 for K throughout this lemma. -/
theorem absorb {c D A₀ z r q d : ℝ} (hD : 0 ≤ D)
    (hK : 2 ≤ K) (hsmall : D * A ≤ c/4 * K) (hz : 0 ≤ z)
    (hstat : K * q ≤ A₀ * r + A * z + E)
    (hder : d ≤ -(c/2) * z + D * (r + q)) :
    d ≤ -(c/4) * z + (D + D / K * A₀) * r + D / K * E := by
  have hk : 0 < K := by linarith
  have he : D / K * A ≤ c/4 := by
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hk).mpr hsmall
  have hb := mul_le_mul_of_nonneg_left hstat (div_nonneg hD hk.le)
  rw [← mul_assoc, div_mul_cancel₀ D hk.ne'] at hb
  linarith only [hb, hder, mul_le_mul_of_nonneg_right he hz]

variable {X : Type*} [MeasurableSpace X] [MetricSpace X]

/-- Data of one slice. The gradients g, Q are squared. Here R is
1 + tr_φ ω₀, with respect to the moving volume μ. -/
structure Slice (X : Type*) [MeasurableSpace X] [TopologicalSpace X] where
  μ : Measure X
  finite : IsFiniteMeasure μ
  F : X → ℝ
  g : X → ℝ
  Q : X → ℝ
  R : X → ℝ
  contF : Continuous F
  contG : Continuous g
  contQ : Continuous Q
  contR : Continuous R
  g_nonneg : ∀ x, 0 ≤ g x
  q_nonneg : ∀ x, 0 ≤ Q x
  r_nonneg : ∀ x, 0 ≤ R x

namespace Slice
attribute [instance] finite
variable (a : Slice X)

def u (δ : ℝ) (x : X) : ℝ := Real.exp (δ * a.F x ^ 2) * a.g x

theorem contU : Continuous (a.u δ) :=
  (continuous_const.mul (a.contF.pow 2)).rexp.mul a.contG

theorem u_nonneg (x : X) : 0 ≤ a.u δ x :=
  mul_nonneg (Real.exp_pos _).le (a.g_nonneg x)

theorem g_le (hδ : 0 < δ) (x : X) : a.g x ≤ a.u δ x :=
  le_mul_of_one_le_left (a.g_nonneg x)
    (Real.one_le_exp (mul_nonneg hδ.le (sq_nonneg _)))

def energy (p δ : ℝ) : ℝ := moment a.μ p (a.u δ)

/-- Dissipative mixed moment appearing before the conversion in (4.164). -/
def dissipation (p δ : ℝ) : ℝ := ∫ x, (a.u δ x) ^ p * a.g x ∂a.μ

/-- (4.164) after bounding the harmless coefficients by C and dropping
the nonpositive gradient and Hessian energies. -/
def Evolution (p δ B C d : ℝ) : Prop :=
  d ≤ -rate p δ B * a.dissipation p δ + C * mixed a.μ p (a.u δ) a.R a.Q

/-- (4.121), separating the trace coefficient from the one to be absorbed. -/
def Static (p K A₀ A E : ℝ) : Prop :=
  K * moment a.μ (p+1) a.Q ≤ A₀ * moment a.μ (p+1) a.R +
    A * moment a.μ (p+1) a.g + E

variable [CompactSpace X] [BorelSpace X]

theorem gradient_le (hp : 0 ≤ p) (hδ : 0 < δ) :
    moment a.μ p a.g ≤ a.energy p δ :=
  moment_mono hp a.contG a.contU a.g_nonneg (a.g_le hδ)

/-- Conversion of the coercive term using |F| ≤ B, with its explicit loss. -/
theorem coercive (h : Good B p δ) (hf : ∀ x, |a.F x| ≤ B) :
    damping δ B * a.energy (p+1) δ ≤ rate p δ B * a.dissipation p δ := by
  have hp := h.large
  have i₁ := integrable_pow (μ := a.μ) (a.contU (δ := δ)) (by linarith : 0 ≤ p+1)
  have i₂ : Integrable (fun x => (a.u δ x) ^ p * a.g x) a.μ :=
    (((Real.continuous_rpow_const (by linarith : 0 ≤ p)).comp a.contU).mul
      a.contG).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold energy moment dissipation
  rw [← integral_const_mul, ← integral_const_mul]
  apply integral_mono (i₁.const_mul _) (i₂.const_mul _)
  intro x
  have he : Real.exp (δ * a.F x ^ 2) ≤ Real.exp (δ * B ^ 2) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by
      simpa using pow_le_pow_left₀ (abs_nonneg _) (hf x) 2) h.positive.le)
  have hh : damping δ B * Real.exp (δ * a.F x ^ 2) ≤ rate p δ B := by
    apply le_trans _ h.rate_lower
    apply (mul_le_mul_of_nonneg_left he h.damping_pos.le).trans
    exact (div_mul_cancel₀ δ (Real.exp_pos _).ne').le
  dsimp only
  rw [Real.rpow_add_one' (a.u_nonneg x) (by linarith)]
  calc _ = damping δ B * Real.exp (δ * a.F x ^ 2) * ((a.u δ x) ^ p * a.g x) := by
           unfold u
           ring
       _ ≤ _ := mul_le_mul_of_nonneg_right hh
          (mul_nonneg (Real.rpow_nonneg (a.u_nonneg x) _) (a.g_nonneg x))

/-- (4.167) including Young's inequality and the exact damping loss. -/
theorem young {d : ℝ} (h : Good B p δ) (hf : ∀ x, |a.F x| ≤ B) (hC : 0 ≤ C)
    (hd : a.Evolution p δ B C d) :
    d ≤ -(damping δ B / 2) * a.energy (p+1) δ +
      cost p C (damping δ B) * (moment a.μ (p+1) a.R + moment a.μ (p+1) a.Q) := by
  have hy := mixed_bound (μ := a.μ) h.large hC h.damping_pos
    a.contU a.contR a.contQ (a.u_nonneg (δ := δ)) a.r_nonneg a.q_nonneg
  unfold Evolution at hd
  change _ ≤ damping δ B / 2 * a.energy (p+1) δ + _ at hy
  linarith only [hd, hy, a.coercive h hf]

/-- Combine with the static lemma at the chosen K. -/
theorem absorbed {A₀ d : ℝ} (h : Good B p δ) (hf : ∀ x, |a.F x| ≤ B)
    (hC : 0 ≤ C) (ha : 0 ≤ A) (hk : threshold p C δ B A ≤ K)
    (hs : a.Static p K A₀ A E) (hd : a.Evolution p δ B C d) :
    d ≤ -(damping δ B / 4) * a.energy (p+1) δ +
      (cost p C (damping δ B) + cost p C (damping δ B) / K * A₀) *
        moment a.μ (p+1) a.R + cost p C (damping δ B) / K * E := by
  have hc := h.damping_pos
  have hb := (div_le_iff₀' (by positivity : 0 < damping δ B / 4)).mp
    ((le_max_right _ _).trans hk)
  have hg := a.gradient_le (by linarith [h.large] : 0 ≤ p+1) h.positive
  have hs' := le_trans hs (add_le_add_left (add_le_add_right
    (mul_le_mul_of_nonneg_left hg ha) _) _)
  exact absorb (cost_nonneg hC hc) (threshold_two.trans hk) hb
    (moment_nonneg _ _ a.u_nonneg) hs' (a.young h hf hC hd)

end Slice
end PCF.ContinuationEstimates.Pressure
