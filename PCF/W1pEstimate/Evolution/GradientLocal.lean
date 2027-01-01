module

public import PCF.W1pEstimate.Evolution.Coefficients
public import PCF.W1pEstimate.Evolution.Pointwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Explicit constants from (4.66) to the test in (4.45)

P₀ bounds the pressure, R₀ is the mean scalar curvature, and τ the
moving trace of background Ricci. The Laplacian of F in the volume
derivative is treated separately by the signed flux in Balance.
-/
@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.Potential
open Static.Potential

variable (b : GradientWeight) {φ F P P₀ R₀ n τ T X Y LH : ℝ}

def sourceCost (P₀ R₀ n : ℝ) :=
  (b.lam+2*b.A)*(b.B+P₀+n) + 2*b.δ*b.B * |R₀|

def linearCost (P₀ R₀ n : ℝ) :=
  sourceCost b P₀ R₀ n + 2*(b.lam+2*b.A) + n + |R₀|

theorem linearCost_nonneg (hp : 0 ≤ P₀) (hn : 1 ≤ n) (R₀ : ℝ) :
    0 ≤ linearCost b P₀ R₀ n := by
  have := b.potential
  have := b.density
  have := b.δ_pos
  have := zero_le_one.trans b.lam_ge
  have := zero_le_one.trans hn
  unfold linearCost sourceCost
  positivity

/-- No cost used here is chosen after the scale. m is the exponent of
the potential test, and C bounds the numerator of the mollifier estimate. -/
def GradientData.of_sources (P₀ R₀ n m K C : ℝ)
    (hp : 0 ≤ P₀) (hn : 1 ≤ n) (hk : 2 ≤ K) (hc : 0 ≤ C) : GradientData :=
  .of_bounds b n m K C (linearCost b P₀ R₀ n) hk hc (linearCost_nonneg b hp hn R₀)

/-- The only zeroth order inputs to the weight equation are |φ|, |F|,
|P|, |R₀| and the Ricci trace bound. -/
theorem source_bound (ha : |φ| ≤ b.A) (hb : |F| ≤ b.B) (hp : |P| ≤ P₀)
    (hn : 1 ≤ n) (ht : 0 ≤ T) (hr : |τ| ≤ b.ric*T)
    (eq : LH = (2*φ-b.lam)*(F+P-n+T) + 2*b.δ*F*(R₀-τ) - 2*X - 2*b.δ*Y) :
    LH ≤ sourceCost b P₀ R₀ n - (b.lam-b.loss)*T - 2*X - 2*b.δ*Y := by
  have hφ : |2*φ-b.lam| ≤ b.lam+2*b.A := abs_le.mpr
    ⟨by linarith [(abs_le.mp ha).1], by linarith [b.lam_ge, (abs_le.mp ha).2]⟩
  have h₁ : (2*φ-b.lam)*(F+P-n) ≤ (b.lam+2*b.A)*(b.B+P₀+n) := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul hφ ((abs_sub _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add hb hp)) (abs_of_nonneg (zero_le_one.trans hn)).le))
      (abs_nonneg _) ((abs_nonneg _).trans hφ)
  have h₂ : 2*b.δ*F*(R₀-τ) ≤ 2*b.δ*b.B * (|R₀| + b.ric*T) := by
    have := b.δ_pos
    have := b.density
    apply (le_abs_self _).trans
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*b.δ)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hb (by positivity))
      ((abs_sub _ _).trans (add_le_add le_rfl hr)) (abs_nonneg _) (by positivity)
  unfold sourceCost GradientWeight.loss
  linarith only [eq, h₁, h₂, mul_le_mul_of_nonneg_right (abs_le.mp ha).2 ht]

/-- L = exp(−H) (∂t−Δ)u, G = |∇₀φ|², M = 2⟨∇₀P,∇₀φ⟩.
m is the exponent after division in (4.45). The displayed volume
contribution is bounded above regardless of the sign of R₀−τ.
The use of the flow is confined to the product, weight and Bochner
formulas. The gain is Static.gradient_gain in diagonal coordinates. -/
theorem gradient_local {G K S A J M L LG z j v m : ℝ}
    (ha : |φ| ≤ b.A) (hb : |F| ≤ b.B) (hp : |P| ≤ P₀)
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hr : |τ| ≤ b.ric*T)
    (hg : 0 ≤ G) (hk : 2 ≤ K) (hs : 0 ≤ S) (ht : 0 ≤ T)
    (hh : 0 ≤ A) (hx : 0 ≤ X) (hy : 0 ≤ Y) (hJ : 0 ≤ J)
    (prod : L = (LH-A)*(G+K) + LG + (2*z - 2*((2*φ-b.lam)*G + 2*b.δ*F*j - v)))
    (eq : LH = (2*φ-b.lam)*(F+P-n+T) + 2*b.δ*F*(R₀-τ) - 2*X - 2*b.δ*Y)
    (gain : b.gain n * G^(n⁻¹) ≤ b.lam/2*T + X/2)
    (bochner : LG ≤ M + b.R*T*G - J - S + 2*n)
    (hj : j^2 ≤ (Y*G)*S) (hv : v^2 ≤ A*X) (hz : z^2 ≤ (A*G)*J) :
    L + ((R₀-τ)/m)*(G+K) ≤ M - S/2 + (G+K) *
      (linearCost b P₀ R₀ n + b.gain n * K^(n⁻¹) - X - b.δ*Y -
        b.damping n * (Real.exp (b.H φ F)*(G+K))^(n⁻¹)) := by
  have hweight := source_bound b ha hb hp hn ht hr eq
  have hcross := b.cross_bound ha hb hg hs hx hy hh hJ hj hv hz
  have he : 0 ≤ 2*(b.lam+2*b.A) := by linarith [b.lam_ge, b.potential]
  have h := gradient_pointwise hg hk ht hh hx hy b.δ_pos.le he b.curvature
    (zero_le_one.trans hn) prod hweight gain bochner hcross (by linarith [b.reserve.2])
  have hk₀ : 0 ≤ K := by linarith
  have h₁ : (R₀-τ)/m ≤ |R₀| + b.lam/4*T := by
    apply (div_le_iff₀ (zero_lt_one.trans_le hm)).mpr
    have ht' : b.ric*T ≤ b.lam/4*T :=
      mul_le_mul_of_nonneg_right (by linarith [b.ricci, b.reserve.1]) ht
    have h₂ := (abs_sub R₀ τ).trans (add_le_add le_rfl (hr.trans ht'))
    exact ((le_abs_self _).trans h₂).trans
      (le_mul_of_one_le_right ((abs_nonneg _).trans h₂) hm)
  have h₂ := b.damp ha hb hn hk₀ hg
  unfold linearCost
  linarith only [h, mul_le_mul_of_nonneg_right h₁ (add_nonneg hg hk₀),
    mul_le_mul_of_nonneg_left h₂ (add_nonneg hg hk₀)]

end PCF.ContinuationEstimates.Potential
