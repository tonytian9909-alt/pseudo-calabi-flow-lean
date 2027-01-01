module

public import PCF.W1pEstimate.Static.GradientParts
public import PCF.W1pEstimate.Static.Pointwise
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fixing the weight in Lemmas 4.9–4.10

This choice uses only slice-uniform bounds. Neither the exponent, the
modulus, the radius nor the Laplacian test's λ enters the drift cost.
-/
@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.Static.Potential
open MeasureTheory

/-- A bounds the normalized potential, B the log density, ric the
background Ricci norm, and R the curvature loss in (4.74). -/
structure GradientWeight where
  A : ℝ
  B : ℝ
  ric : ℝ
  R : ℝ
  potential : 0 ≤ A
  density : 0 ≤ B
  ricci : 0 ≤ ric
  curvature : 0 ≤ R

namespace GradientWeight
variable (b : GradientWeight)

def ε := 1 / (2*(b.B+1))
def δ := b.ε / (4*(b.B+1))
def loss := 2*b.A + 2*b.δ*b.B*b.ric
def lam := max (8*b.ric+1) (4*(b.loss+b.R+1))
def height := b.lam*b.A + b.A^2 + b.δ*b.B^2
def D := 2*(b.lam+2*b.A)^2 + 4*(1+2*b.δ*b.B)^2/b.δ
def H (φ F : ℝ) := -b.lam*φ + φ^2 + b.δ*F^2

theorem ε_pos : 0 < b.ε := by have := b.density; unfold ε; positivity
theorem δ_pos : 0 < b.δ := by have := b.ε_pos; have := b.density; unfold δ; positivity
theorem drift_nonneg : 0 ≤ b.D := by have := b.δ_pos; unfold D; positivity

/-- Exactly the two coefficients spent in Static.gradient_cross. -/
theorem cross : 2*b.δ*b.B*b.ε ≤ b.δ ∧ 2*b.δ*b.B/b.ε ≤ 1/2 := by
  have h : 0 < b.B+1 := by linarith [b.density]
  have h₁ : 2*b.B*b.ε < 1 := by
    unfold ε
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity : 0 < 2*(b.B+1))]
    linarith
  constructor
  · linarith only [mul_lt_mul_of_pos_left h₁ b.δ_pos]
  · apply (div_le_iff₀ b.ε_pos).mpr
    unfold δ
    rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 4*(b.B+1))]
    linarith only [b.ε_pos]

theorem lam_ge : 1 ≤ b.lam := by
  unfold lam
  exact le_trans (by linarith [b.ricci]) (le_max_left _ _)

theorem reserve : 8*b.ric < b.lam ∧ b.loss + b.R + 1 ≤ b.lam/4 := by
  unfold lam
  constructor
  · exact lt_of_lt_of_le (lt_add_one _) (le_max_left _ _)
  · linarith only [le_max_right (8*b.ric+1) (4*(b.loss+b.R+1))]

variable {φ F : ℝ}

/-- The coefficient of the inverse trace in (4.67). -/
theorem trace_loss (ha : |φ| ≤ b.A) (hb : |F| ≤ b.B) :
    2*φ + 2*b.δ*|F| * b.ric ≤ b.loss := by
  unfold loss
  have := b.δ_pos
  exact add_le_add (by linarith [(abs_le.mp ha).2])
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by positivity)) b.ricci)

theorem bounds (ha : |φ| ≤ b.A) (hb : |F| ≤ b.B) :
    -(b.lam*b.A) ≤ b.H φ F ∧ b.H φ F ≤ b.height := by
  have hl := zero_le_one.trans b.lam_ge
  have hf : F^2 ≤ b.B^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hb 2
  have hv : φ^2 ≤ b.A^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) ha 2
  unfold H height
  constructor
  · linarith only [mul_le_mul_of_nonneg_left (abs_le.mp ha).2 hl, sq_nonneg φ,
      mul_nonneg b.δ_pos.le (sq_nonneg F)]
  · linarith only [mul_le_mul_of_nonneg_left (abs_le.mp ha).1 hl, hv,
      mul_le_mul_of_nonneg_left hf b.δ_pos.le]

/-- (4.77)–(4.80). The sign here is the one in ∂t−Δ. In particular
F may have either sign. j is the background pairing of ∇F and ∇φ,
v the moving pairing of ∇H and ∇φ. z is the signed pure Hessian term. -/
theorem cross_bound {G S X Y A J z j v : ℝ}
    (ha : |φ| ≤ b.A) (hb : |F| ≤ b.B) (hg : 0 ≤ G) (hs : 0 ≤ S)
    (hx : 0 ≤ X) (hy : 0 ≤ Y) (hh : 0 ≤ A) (hp : 0 ≤ J)
    (hj : j^2 ≤ (Y*G)*S) (hv : v^2 ≤ A*X) (hz : z^2 ≤ (A*G)*J) :
    2*z - 2*((2*φ-b.lam)*G + 2*b.δ*F*j - v) ≤
      A*G + J + 2*(b.lam+2*b.A)*G + b.δ*Y*G + S/2 + A + X := by
  have hv' := Kahler.complete_square zero_lt_one hh hx hv
  have hj' := Kahler.complete_square b.ε_pos (mul_nonneg hy hg) hs
    (z := |j|) (by simpa using hj)
  have hf : -(F*j) ≤ b.B * |j| := (neg_le_abs _).trans
    (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hb (abs_nonneg _))
  have hφ := mul_le_mul_of_nonneg_right (abs_le.mp ha).1 hg
  have hd := b.δ_pos
  have h₁ := mul_le_mul_of_nonneg_left hf hd.le
  have h₂ := mul_le_mul_of_nonneg_left hj' (mul_nonneg hd.le b.density)
  have h₃ : 2*b.δ*b.B/b.ε*S = 2*b.δ*b.B*(S/b.ε) := by ring
  rw [sub_eq_add_neg (2*z)]
  apply Static.gradient_cross hh hg hs hy hp hz b.cross.1 b.cross.2
  rw [h₃]
  linarith only [hφ, hv', h₁, h₂]

/-- A normed-space estimate for the derivative of H+F. -/
theorem drift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ha : |φ| ≤ b.A) (hb : |F| ≤ b.B) (x y : E) :
    ‖(2*φ-b.lam) • x + (1+2*b.δ*F) • y‖^2 ≤ b.D * (‖x‖^2 + b.δ/2*‖y‖^2) := by
  have hd := b.δ_pos
  have h₁ : |2*φ-b.lam| ≤ b.lam+2*b.A := by
    rw [abs_le] at ha ⊢
    constructor <;> linarith [b.lam_ge]
  have h₂ : |1+2*b.δ*F| ≤ 1+2*b.δ*b.B := by
    rw [abs_le] at hb ⊢
    constructor <;> linarith [mul_le_mul_of_nonneg_left hb.1 hd.le,
      mul_le_mul_of_nonneg_left hb.2 hd.le]
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  apply (pow_le_pow_left₀ (by positivity) (add_le_add
    (mul_le_mul_of_nonneg_right h₁ (norm_nonneg x))
    (mul_le_mul_of_nonneg_right h₂ (norm_nonneg y))) 2).trans
  unfold D
  generalize b.lam+2*b.A = a
  generalize 1+2*b.δ*b.B = c
  have h₃ : 0 ≤ 4*c^2/b.δ * ‖x‖^2 := by positivity
  have h₄ : 0 ≤ a^2*b.δ*‖y‖^2 := by positivity
  have h₅ : 4*c^2/b.δ * b.δ * ‖y‖^2 = 4*c^2*‖y‖^2 := by rw [div_mul_cancel₀ _ hd.ne']
  linarith only [sq_nonneg (a*‖x‖-c*‖y‖), h₃, h₄, h₅]

/-- The numerator in (4.49), using the background gradient bound C/r. -/
def smoothing (C : ℝ) := 2*Real.exp (b.height/2)*C

theorem smooth_pair {p C r G K z : ℝ} (ha : |φ| ≤ b.A) (hb : |F| ≤ b.B)
    (hc : 0 ≤ C) (hr : 0 < r) (hg : 0 ≤ G) (hk : 2 ≤ K)
    (hz : z^2 ≤ G*(C/r)^2) :
    let W := Real.exp (b.H φ F)
    let u := W*(G+K)
    2*(u^(p-1)*(W*z)) ≤ b.smoothing C/r * u^(p-1/2) := by
  intro W u
  have hw : 0 < W := Real.exp_pos _
  have hu : 0 < u := mul_pos hw (by linarith)
  have h₁ : W ≤ Real.exp (b.height/2)^2 := by
    rw [sq, ← Real.exp_add, add_halves]
    exact Real.exp_le_exp.mpr (b.bounds ha hb).2
  have h₂ : W*G ≤ u := mul_le_mul_of_nonneg_left (by linarith) hw.le
  have h₃ : (W*z)^2 ≤ (Real.exp (b.height/2)*(C/r)*u^(1/2:ℝ))^2 := by
    rw [mul_pow, mul_pow, mul_pow, ← Real.sqrt_eq_rpow, Real.sq_sqrt hu.le]
    calc
      _ ≤ W^2*(G*(C/r)^2) := mul_le_mul_of_nonneg_left hz (sq_nonneg _)
      _ = W*(W*G)*(C/r)^2 := by ring
      _ ≤ Real.exp (b.height/2)^2*u*(C/r)^2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul h₁ h₂ (by positivity) (by positivity)) (sq_nonneg _)
      _ = _ := by ring
  have h₄ : W*z ≤ Real.exp (b.height/2)*(C/r)*u^(1/2:ℝ) :=
    le_of_sq_le_sq h₃ (by positivity)
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₄
    (Real.rpow_nonneg hu.le (p-1))) (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [show u^(p-1/2) = u^(p-1)*u^(1/2:ℝ) by rw [← Real.rpow_add hu]; congr 1; ring]
  unfold smoothing
  exact le_of_eq (by ring)

/-- Compare the unweighted moment in the moving volume (ρ=1) or
background volume (ρ=exp(−F)). The factor is fixed after the exponent. -/
def factor (m : ℝ) := Real.exp b.B * Real.exp (b.lam*b.A)^m

theorem unweight {m K G ρ : ℝ} (ha : |φ| ≤ b.A) (hb : |F| ≤ b.B)
    (hm : 0 ≤ m) (hk : 0 ≤ K) (hg : 0 ≤ G) (hρ : ρ ≤ Real.exp b.B) :
    ρ*G^m ≤ b.factor m * (Real.exp (b.H φ F)*(G+K))^m := by
  have h : G ≤ Real.exp (b.lam*b.A) * (Real.exp (b.H φ F)*(G+K)) := by
    rw [← mul_assoc, ← Real.exp_add]
    exact (le_add_of_nonneg_right hk).trans (le_mul_of_one_le_left (add_nonneg hg hk)
      (Real.one_le_exp (by linarith only [(b.bounds ha hb).1])))
  unfold factor
  rw [mul_assoc, ← Real.mul_rpow (Real.exp_pos _).le (by positivity)]
  exact mul_le_mul hρ (Real.rpow_le_rpow hg h hm) (by positivity) (Real.exp_pos _).le

/-- Same control after multiplying by any nonnegative integrable weight.
The criterion is stated for the scalar energies so the frame can vary. -/
theorem drift_integral {M : Type*} [MeasurableSpace M] {μ : Measure M}
    {X Y Z : M → ℝ} (hx : Integrable X μ) (hy : Integrable Y μ) (hz : Integrable Z μ)
    (hd : ∀ x, Z x ≤ b.D*(X x + b.δ/2*Y x)) :
    (∫ x, Z x ∂μ) ≤ b.D*((∫ x, X x ∂μ) + b.δ/2*(∫ x, Y x ∂μ)) := by
  rw [← integral_const_mul, ← integral_add hx (hy.const_mul _), ← integral_const_mul]
  exact integral_mono hz ((hx.add (hy.const_mul _)).const_mul _) hd

/-- The coefficient in (4.69), and the smaller coefficient after
replacing G = |∇₀φ|² by u = exp(H) (G+K). -/
def gain (n : ℝ) := Real.exp (-b.B)^(n⁻¹)/2
def damping (n : ℝ) := b.gain n / Real.exp b.height^(n⁻¹)

theorem gain_pos (n : ℝ) : 0 < b.gain n := by unfold gain; positivity
theorem damping_pos (n : ℝ) : 0 < b.damping n := by unfold damping gain; positivity

theorem damp {n K G : ℝ} (ha : |φ| ≤ b.A) (hb : |F| ≤ b.B)
    (hn : 1 ≤ n) (hk : 0 ≤ K) (hg : 0 ≤ G) :
    b.damping n * (Real.exp (b.H φ F)*(G+K))^(n⁻¹) ≤
      b.gain n * G^(n⁻¹) + b.gain n * K^(n⁻¹) := by
  have hp := inv_nonneg.mpr (zero_le_one.trans hn)
  have h := Real.rpow_le_rpow (Real.exp_pos _).le
    (Real.exp_le_exp.mpr (b.bounds ha hb).2) hp
  rw [Real.mul_rpow (Real.exp_pos _).le (add_nonneg hg hk), ← mul_add]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul h
    (Real.rpow_add_le_add_rpow hg hk hp (inv_le_one_of_one_le₀ hn))
    (by positivity) (by positivity)) (b.damping_pos n).le).trans
  rw [← mul_assoc, damping, div_mul_cancel₀ _ (by positivity)]

end GradientWeight
end PCF.ContinuationEstimates.Static.Potential
