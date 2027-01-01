module

public import PCF.W1pEstimate.Evolution.PressureVolume
public import PCF.W1pEstimate.Static.PressureSigned
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Signed ordinary pairings in the density evolution, (4.159)–(4.160)

Use W = exp(δ F²), u = W g and D = ΔP. The flux is W D ∇F.
Differentiating u, W and F gives three terms, carrying p(p−1), p and p
respectively. The order of choice only uses B, p, δ, dimension and
the Poisson cost N. No pressure approximation occurs here.
-/
@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.Pressure.Slice
open MeasureTheory Kahler
open Static.Pressure (pow_cont integrable testPair)
open Static.Pressure.Signed (j₁ weighted_parts)

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] (a : Slice X)
  {p δ B N n C : ℝ} {D L S H G J : X → ℝ}

/-- D = ΔP, L = ΔF, S = ⟨∂F,∂D⟩ and J = ⟨∂u,∂F⟩. -/
def densityFlux (δ : ℝ) (D L S J : X → ℝ) : Prop :=
  Green a.μ (a.u δ)
    (fun x => Real.exp (δ * a.F x^2) * (S x + (2*δ*a.F x*a.g x*D x + L x*D x)))
    (fun x => Real.exp (δ * a.F x^2)*D x*J x)

def gradPart (p δ : ℝ) (D J : X → ℝ) : ℝ :=
  p * j₁ a.μ p (a.u δ) (fun x => Real.exp (δ * a.F x^2)) D J

def weightPart (p δ : ℝ) (D : X → ℝ) : ℝ :=
  2*a.tested p δ (fun x => 2*δ*a.F x*a.g x*D x)

def lapPart (p δ : ℝ) (D L : X → ℝ) : ℝ :=
  2*a.tested p δ (fun x => L x*D x)

private theorem exp_le (hd : 0 ≤ δ) (hf : ∀ x, |a.F x| ≤ B) (x : X) :
    Real.exp (δ*a.F x^2) ≤ Real.exp (δ*B^2) :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hf x) 2) hd)

private theorem lap_sq_le (h : ∀ x, |D x| ≤ N * a.R x) (x : X) :
    D x ^ 2 ≤ N^2 * a.R x^2 := by
  simpa only [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) (h x) 2

variable [CompactSpace X] [BorelSpace X]

theorem integration (hp : 2 ≤ p) (cd : Continuous D) (cl : Continuous L) (cs : Continuous S)
    (flux : a.densityFlux δ D L S J) :
    2*a.tested p δ S = -a.gradPart p δ D J - a.weightPart p δ D - a.lapPart p δ D L := by
  have cw : Continuous (fun x => Real.exp (δ*a.F x^2)) :=
    (continuous_const.mul (a.contF.pow 2)).rexp
  have c₁ : Continuous (fun x => 2*δ*a.F x*a.g x*D x) :=
    ((continuous_const.mul a.contF).mul a.contG).mul cd
  have h := weighted_parts hp a.contU cw cs (c₁.add (cl.mul cd)) flux
  have ci := (pow_cont (a.contU (δ := δ)) (by linarith : 0 ≤ p-1)).mul cw
  unfold gradPart weightPart lapPart
  simp only [tested_eq_testPair, testPair]
  unfold testPair at h
  simp only [Pi.add_apply, Pi.mul_apply, mul_add] at h
  erw [integral_add (integrable (ci.mul c₁)) (integrable (ci.mul (cl.mul cd)))] at h
  simp only [Pi.mul_apply] at h
  linarith only [congrArg (p * ·) h]

private theorem second_gram {b : ℝ} {Y z : X → ℝ}
    (hp : 2 ≤ p) (hb : 0 ≤ b) (hc : 0 ≤ C) (cy : Continuous Y) (cz : Continuous z)
    (hy : ∀ x, 0 ≤ Y x)
    (h : ∀ x, b * z x ^ 2 ≤ Y x * (C * ((a.u δ x)^(p-1) * a.R x^2))) :
    (2*b * ∫ x, z x ∂a.μ)^2 ≤ 4*(b * ∫ x, Y x ∂a.μ)*(C * a.second p δ) := by
  have ci := (pow_cont (a.contU (δ := δ)) (by linarith : 0 ≤ p-1)).mul (a.contR.pow 2)
  have hh := integral_gram (μ := a.μ) ((integrable cy).const_mul b)
    ((integrable ci).const_mul C) ((integrable cz).const_mul b)
    (fun x => mul_nonneg hb (hy x)) (fun x => mul_nonneg hc
      (mul_nonneg (Real.rpow_nonneg (a.u_nonneg x) _) (sq_nonneg _)))
    (fun x => by
      dsimp
      rw [mul_pow, sq b, mul_assoc b b, mul_assoc b (Y x)]
      exact mul_le_mul_of_nonneg_left (h x) hb)
  simp only [integral_const_mul, Pi.mul_apply, Pi.pow_apply] at hh
  unfold second
  linarith only [hh]

theorem gradPart_sq (hp : 2 ≤ p) (hδ : 0 ≤ δ) (hf : ∀ x, |a.F x| ≤ B)
    (cd : Continuous D) (cj : Continuous J) (cg : Continuous G) (hg : ∀ x, 0 ≤ G x)
    (hd : ∀ x, |D x| ≤ N * a.R x) (hj : ∀ x, J x ^ 2 ≤ G x * a.g x)
    (cost : p*(p-1)*Real.exp (δ*B^2)*N^2 ≤ C) :
    (a.gradPart p δ D J)^2 ≤ 4 * (∫ x, a.dirichlet p δ G x ∂a.μ) * (C*a.second p δ) := by
  have hb : 0 ≤ p*(p-1) := mul_nonneg (by linarith) (by linarith)
  have hc : 0 ≤ C := le_trans (mul_nonneg (mul_nonneg hb (Real.exp_pos _).le)
    (sq_nonneg _)) cost
  have cu := pow_cont (a.contU (δ := δ)) (sub_nonneg.mpr hp)
  have cw : Continuous (fun x => Real.exp (δ*a.F x^2)) :=
    (continuous_const.mul (a.contF.pow 2)).rexp
  have hdir : (∫ x, a.dirichlet p δ G x ∂a.μ) =
      p*(p-1) * ∫ x, a.u δ x ^ (p-2)*G x ∂a.μ := by
    simp only [dirichlet, mul_assoc, integral_const_mul]
  rw [gradPart, j₁, ← mul_assoc, show p*(2*(p-1)) = 2*(p*(p-1)) by ring, hdir]
  refine a.second_gram hp hb hc (cu.mul cg) (cu.mul ((cw.mul cd).mul cj))
    (fun x => mul_nonneg (Real.rpow_nonneg (a.u_nonneg x) _) (hg x)) ?_
  intro x
  have w := Real.exp_pos (δ*a.F x^2)
  have hu : a.u δ x ^ (p-1) = a.u δ x ^ (p-2) * (Real.exp (δ*a.F x^2)*a.g x) := by
    change _ = a.u δ x ^ (p-2) * a.u δ x
    rw [← Real.rpow_add_one' (a.u_nonneg x)
      (by linarith : p-2+1 ≠ 0), show p-2+1 = p-1 by ring]
  have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul (a.lap_sq_le hd x) (hj x)
    (sq_nonneg _) (by positivity)) (mul_nonneg hb
      (sq_nonneg (a.u δ x ^ (p-2) * Real.exp (δ*a.F x^2))))
  have h₂ := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (a.exp_le hδ hf x) hb) (sq_nonneg N)).trans cost
  rw [hu]
  have hh := mul_le_mul_of_nonneg_right h₂ (mul_nonneg (mul_nonneg (sq_nonneg
    (a.u δ x ^ (p-2))) (hg x)) (mul_nonneg (mul_nonneg w.le (a.g_nonneg x))
      (sq_nonneg (a.R x))))
  linarith only [h₁, hh]

theorem lapPart_sq (hp : 2 ≤ p) (hδ : 0 ≤ δ) (hf : ∀ x, |a.F x| ≤ B)
    (cd : Continuous D) (cl : Continuous L) (ch : Continuous H) (hh : ∀ x, 0 ≤ H x)
    (hd : ∀ x, |D x| ≤ N * a.R x) (hl : ∀ x, L x ^ 2 ≤ n * H x)
    (cost : p*Real.exp (δ*B^2)*n*N^2 ≤ C) (hn : 0 ≤ n) :
    (a.lapPart p δ D L)^2 ≤ 4 * a.tested p δ H * (C*a.second p δ) := by
  have hb : 0 ≤ p := by linarith
  have hc : 0 ≤ C := le_trans (by positivity) cost
  have cw : Continuous (fun x => Real.exp (δ*a.F x^2)) :=
    (continuous_const.mul (a.contF.pow 2)).rexp
  have ci := (pow_cont (a.contU (δ := δ)) (by linarith : 0 ≤ p-1)).mul cw
  rw [lapPart, tested_eq_testPair, tested_eq_testPair, ← mul_assoc 2]
  refine a.second_gram hp hb hc (ci.mul ch) (ci.mul (cl.mul cd))
    (fun x => mul_nonneg (mul_nonneg (Real.rpow_nonneg (a.u_nonneg x) _)
      (Real.exp_pos _).le) (hh x)) ?_
  intro x
  have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul (hl x) (a.lap_sq_le hd x)
    (sq_nonneg _) (mul_nonneg hn (hh x))) (mul_nonneg hb
      (sq_nonneg (a.u δ x ^ (p-1) * Real.exp (δ*a.F x^2))))
  have h₂ := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (a.exp_le hδ hf x) hb) hn) (sq_nonneg N)).trans cost
  have ht := mul_le_mul_of_nonneg_right h₂ (mul_nonneg (mul_nonneg (sq_nonneg
    (a.u δ x ^ (p-1))) (hh x)) (mul_nonneg (Real.exp_pos (δ*a.F x^2)).le
      (sq_nonneg (a.R x))))
  linarith only [h₁, ht]

theorem weightPart_abs (hp : 2 ≤ p) (hδ : 0 ≤ δ) (hf : ∀ x, |a.F x| ≤ B)
    (hd : ∀ x, |D x| ≤ N * a.R x) (cost : 4*p*δ*B*N ≤ C) :
    |a.weightPart p δ D| ≤ C*a.first p δ a.R := by
  have hb : 0 ≤ p := by linarith
  have hi := (integrable (μ := a.μ) ((pow_cont (a.contU (δ := δ)) hb).mul a.contR)).const_mul C
  rw [weightPart, tested, ← integral_const_mul, first, ← integral_const_mul, ← Real.norm_eq_abs]
  apply MeasureTheory.norm_integral_le_of_norm_le hi
  refine Filter.Eventually.of_forall fun x => ?_
  have he : a.u δ x ^ p = a.u δ x ^ (p-1) * a.u δ x := by
    rw [← Real.rpow_add_one' (a.u_nonneg x) (by linarith : p-1+1 ≠ 0), sub_add_cancel]
  have h₁ := mul_le_mul (hf x) (hd x) (abs_nonneg _) ((abs_nonneg _).trans (hf x))
  have h₂ := mul_le_mul_of_nonneg_left h₁ (mul_nonneg
    (show 0 ≤ 4*p*δ by positivity) (Real.rpow_nonneg (a.u_nonneg (δ := δ) x) p))
  have h₃ := mul_le_mul_of_nonneg_right cost (mul_nonneg
    (Real.rpow_nonneg (a.u_nonneg (δ := δ) x) p) (a.r_nonneg x))
  rw [Real.norm_eq_abs]
  simp only [multiplier, abs_mul, abs_of_nonneg hb, abs_of_nonneg hδ,
    abs_of_nonneg (a.g_nonneg x), abs_of_pos (Real.exp_pos _), abs_of_nonneg (Real.rpow_nonneg
      (a.u_nonneg (δ := δ) x) (p-1)), abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine le_trans ?_ h₃
  rw [he] at h₂ ⊢
  unfold u at h₂ ⊢
  linarith only [h₂]

end PCF.ContinuationEstimates.Pressure.Slice
