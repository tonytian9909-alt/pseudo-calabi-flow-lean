module

public import PCF.W1pEstimate.Evolution.SmallF
import Kahler.QuadraticAbsorption
import Mathlib.Tactic.Linarith

/-!
# Testing the small log density evolution

Cheng–Tian (4.205) and the test behind (4.206).

Apply (4.149)–(4.163) with the weight K of §4.2. The tensor identities,
the differentiated integral and signed Stokes identities are inputs. The
square completions and combination of the terms are scalar arguments.
-/

@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.SmallF
open MeasureTheory

/-- Values of the contractions at one point. The arguments are K, the
curvature bound C, f = F, g = |∇F|², a = 1 + tr. The fields pure and mixed
are squared Hessian norms, and B is |∇(KF²)|² |∇F|². -/
structure Bochner (K C f g a : ℝ) where
  heat : ℝ
  timeG : ℝ
  lapG : ℝ
  reaction : ℝ
  ricci : ℝ
  volumeCost : ℝ
  Fpair : ℝ
  Ppair : ℝ
  gradTime : ℝ
  gradLap : ℝ
  pure : ℝ
  mixed : ℝ
  crossPure : ℝ
  crossMixed : ℝ
  B : ℝ
  pure_nonneg : 0 ≤ pure
  mixed_nonneg : 0 ≤ mixed
  B_eq : B = 4*K^2*f^2*g^2
  gramPure : crossPure^2 ≤ B * pure
  gramMixed : crossMixed^2 ≤ B * mixed
  reaction_bound : |reaction| ≤ C * a
  curvature : -ricci + volumeCost * g ≤ C * a * g
  time : timeG = -(Fpair + Ppair) + 2 * gradTime
  laplace : lapG = pure + mixed + 2 * gradLap + ricci - Fpair
  product : heat = -2*K*g^2 + 2*K*f*reaction*g + (timeG-lapG) - B -
    2 * (crossPure + crossMixed)

namespace Bochner
variable {K C f g a : ℝ} (b : Bochner K C f g a)

/-- Move the pressure terms and the good Hessian term of (4.156) to the
left. The heat variable denotes exp(-KF²)(∂t − Δ)u. The extra volumeCost
accounts for the zeroth order terms from the moving measure (divided by p)
and −ΔP in (4.157)–(4.158). Both enter the curvature bound. -/
def corrected : ℝ :=
  b.heat + 3/4*b.mixed + b.Ppair - 2*(b.gradTime-b.gradLap) + b.volumeCost*g

/-- (4.150)–(4.156). No sign assumption is made on the two cross terms. -/
theorem bound {v : ℝ} (hK : 0 ≤ K) (hg : 0 ≤ g) (hf : |f| ≤ v) :
    b.corrected ≤ -(2*K - 16*K^2*v^2) * g^2 + C*(2*K*v+1)*a*g := by
  have hB : 0 ≤ b.B := by rw [b.B_eq]; positivity
  have h := Kahler.hessian_absorption (by norm_num : (0:ℝ) < 1/4) hB
    b.pure_nonneg b.mixed_nonneg b.gramPure b.gramMixed
  have hsv := pow_le_pow_left₀ (abs_nonneg f) hf 2
  rw [sq_abs] at hsv
  have h₃ := mul_le_mul_of_nonneg_right hsv (show 0 ≤ K^2*g^2 by positivity)
  have hfr : f*b.reaction ≤ v*(C*a) := (le_abs_self (f*b.reaction)).trans (by
    rw [abs_mul]
    exact mul_le_mul hf b.reaction_bound (abs_nonneg _) ((abs_nonneg f).trans hf))
  have h₄ := mul_le_mul_of_nonneg_left hfr (mul_nonneg hK hg)
  unfold corrected
  linarith only [h, h₃, h₄, b.product, b.time, b.laplace, b.B_eq, b.curvature]

/-- Pointwise term left in the differentiated moment after singling out
the pressure terms and the Hessian energy, as in (4.158). -/
def tested (p u : ℝ) : ℝ :=
  p * u ^ (p-1) * Real.exp (K*f^2) * b.corrected +
    p * u ^ p * (1/(2*(p-1))) * g

theorem tested_le {p v u : ℝ} (hp : 1 < p) (hK : 0 ≤ K) (hg : 0 ≤ g)
    (hf : |f| ≤ v) (hu : u = Real.exp (K*f^2) * g) :
    b.tested p u ≤ p * u ^ p * (-(2*K - 16*K^2*v^2 - 1/(2*(p-1))) * g +
      C * (2*K*v+1) * a) := by
  have hp0 := zero_lt_one.trans hp
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have hu' : u ^ (p-1) * Real.exp (K*f^2) * g = u ^ p := by
    rw [mul_assoc, ← hu, ← Real.rpow_add_one' hu0 (by linarith : p-1+1 ≠ 0),
      sub_add_cancel]
  have hb := mul_le_mul_of_nonneg_left (b.bound hK hg hf)
    (show 0 ≤ p * u ^ (p-1) * Real.exp (K*f^2) by positivity)
  unfold tested
  apply le_trans (add_le_add_left hb _)
  rw [← hu']
  exact le_of_eq (by ring)

end Bochner

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
namespace Slice
variable (s : Slice X)

/-- Common cost in the first and third terms of (4.159). -/
def quadraticTrace (p K C : ℝ) (x : X) : ℝ :=
  C * p * s.u K x ^ (p-1) * Real.exp (K*s.F x ^ 2) * (1+s.tr x)^2

def linearTrace (p K C v : ℝ) (x : X) : ℝ :=
  C * K * v * p * s.u K x ^ p * (1+s.tr x)

def pressureCost (p K : ℝ) (x : X) : ℝ :=
  32 * p^2 * s.u K x ^ p * Real.exp (K*s.F x ^ 2) * s.gradP x^2

/-- Signed integrations by parts of (4.158)–(4.163). The pressure term J
splits into the pairing with ∇u, the derivative of the exponential weight,
and the ΔF ΔP pairing. Their signs are those after moving them into the
upper bound for the derivative. The Gram bounds include the curvature
and dimension constants in C. The last wedge bound is still geometric. -/
structure Stokes (p K C v d : ℝ) where
  b : ∀ x, Bochner K C (s.F x) (s.gradF x ^ 2) (1+s.tr x)
  regular : Integrable (fun x => (b x).tested p (s.u K x)) s.μ
  G : ℝ
  H : ℝ
  J : ℝ
  J₁ : ℝ
  J₂ : ℝ
  J₃ : ℝ
  W : ℝ
  dirichlet : 0 ≤ G
  hessian : 0 ≤ H
  differentiated : d ≤ -(p*(p-1)/2)*G - (3/4)*H +
    (∫ x, (b x).tested p (s.u K x) ∂s.μ) + J + W
  parts : J = J₁ + J₂ + J₃
  first : J₁^2 ≤ (p*(p-1)*G) * ((p-1) * (∫ x, s.quadraticTrace p K C x ∂s.μ) / 4)
  weight : J₂ ≤ ∫ x, s.linearTrace p K C v x ∂s.μ
  laplace : J₃^2 ≤ H * (∫ x, s.quadraticTrace p K C x ∂s.μ)
  wedge : W ≤ p*(p-1)/16*G + H/8 + ∫ x, s.pressureCost p K x ∂s.μ

variable {p K C v d : ℝ} {s : Slice X}
variable [CompactSpace X] [OpensMeasurableSpace X]

/-- Construct (4.206) from the individual identities and estimates. -/
theorem Stokes.tested (h : s.Stokes p K C v d) (hp : 1 < p) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hf : ∀ x, |s.F x| ≤ v) : s.Tested p K C v d := by
  have hp0 := zero_lt_one.trans hp
  have hpm := sub_nonneg.mpr hp.le
  have hG := h.dirichlet
  have hu := (s.u_cont K).rpow_const (p := p) fun _ => Or.inr hp0.le
  have hu' := (s.u_cont K).rpow_const (p := p-1) fun _ => Or.inr hpm
  have he : Continuous fun x => Real.exp (K * s.F x ^ 2) :=
    (continuous_const.mul (s.contF.pow 2)).rexp
  have ha : Continuous fun x => 1 + s.tr x := continuous_const.add s.contTr
  have hq : Integrable (s.quadraticTrace p K C) s.μ :=
    s.integrable (((continuous_const.mul hu').mul he).mul (ha.pow 2))
  have hl : Integrable (s.linearTrace p K C v) s.μ :=
    s.integrable ((continuous_const.mul hu).mul ha)
  have hw : Integrable (s.pressureCost p K) s.μ :=
    s.integrable (((continuous_const.mul hu).mul he).mul (s.contGradP.pow 2))
  have hq0 : 0 ≤ ∫ x, s.quadraticTrace p K C x ∂s.μ := by
    refine integral_nonneg fun x => ?_
    have hux := s.u_nonneg K x
    unfold quadraticTrace
    positivity
  have hd : 0 ≤ p*(p-1)*h.G := by positivity
  have h₁ := Kahler.gram_young 1 (by norm_num : (0:ℝ) < 1/16) hd
    (div_nonneg (mul_nonneg hpm hq0) (by norm_num)) h.first
  have h₃ := Kahler.gram_young 1 (by norm_num : (0:ℝ) < 1/4) h.hessian hq0 h.laplace
  have h₀ := h.regular
  have h₁' := hq.const_mul (p-1)
  have hi := integral_mono ((((h₀.add h₁').add hl).add hq).add hw)
    (s.integrable (s.integrand_cont hp K C v)) (fun x => by
      simp only [Pi.add_apply]
      unfold integrand source quadraticTrace linearTrace pressureCost
      linarith only [(h.b x).tested_le hp hK (sq_nonneg _) (hf x) (u := s.u K x) rfl])
  rw [integral_add' (((h₀.add h₁').add hl).add hq) hw,
    integral_add' ((h₀.add h₁').add hl) hq, integral_add' (h₀.add h₁') hl,
    integral_add' h₀ h₁', integral_const_mul] at hi
  refine ⟨h.G, h.H, h.dirichlet, h.hessian, ?_⟩
  linarith only [hi, h.differentiated, h.parts, h₁, h.weight, h₃, h.wedge, hd, h.hessian]

end Slice
end PCF.ContinuationEstimates.SmallF
