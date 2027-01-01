module

public import Kahler.QuadraticAbsorption
public import PCF.W1pEstimate.Evolution.PressureSlice
public import PCF.W1pEstimate.Static.PressureBochner
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The evolution test (4.149)–(4.164)

The geometric Bochner identities and integration by parts are inputs.
Mixed contractions are kept with their signs. In particular (4.158) has
a **negative** wedge term, so an upper bound on the unsigned expression
printed in (4.163) would not be enough unless the estimate holds in both
directions. Constants in the tests may include dimension factors in the
comparison between the trace and Hilbert–Schmidt norm of a Hessian.
-/

@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.Pressure

variable {B p δ C : ℝ}

/-- Square completion underlying (4.153) and (4.155). The cross term
denotes twice the real part of the pairing. -/
theorem complete_square {a b z : ℝ} (hz : z ^ 2 ≤ 4 * a * b)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + z + b := by
  have h := Kahler.complete_square zero_lt_one ha hb (z := -z/2) (by linarith only [hz])
  linarith only [h]

/-- The scalar contractions in (4.149)–(4.152). g is the squared gradient,
H and J are the squared mixed and pure Hessian norms, L = Δ_φ P, W is the
wedge contraction, S = ∇_φ F · ∇_φ Δ_φ P. x and y include the factor 2. -/
structure Bochner (F g R δ C z H W S : ℝ) where
  time : ℝ
  lap : ℝ
  hessF : ℝ
  hessP : ℝ
  ric : ℝ
  timePair : ℝ
  lapPair : ℝ
  J : ℝ
  L : ℝ
  x : ℝ
  y : ℝ
  chain : z / Real.exp (δ * F^2) =
    -2*δ*g^2 + 2*δ*F*L*g + (time - lap) - 4*δ^2*F^2*g^2 - x - y
  timeIdentity : time = -hessF - hessP + 2*timePair
  lapIdentity : lap = J + H + 2*lapPair + ric - hessF
  equation : timePair - lapPair = S
  wedge : hessP = L*g + W
  pure : 0 ≤ J
  mixed : 0 ≤ H
  purePair : y^2 ≤ 4 * (4*δ^2*F^2*g^2) * J
  mixedPair : x^2 ≤ 4 * (4*δ^2*F^2*g^2) * H
  lowerOrder : 2*δ*F*L*g - L*g - ric ≤ C * R * g

/-- (4.157). Both cross terms enter with a minus sign, as in (4.149). -/
theorem Bochner.source {F g R z H W S : ℝ} (b : Bochner F g R δ C z H W S)
    (hf : |F| ≤ B) :
    z ≤ Real.exp (δ * F^2) *
      (-(2*δ - 16*δ^2*B^2)*g^2 + C*R*g - 3/4*H - W + 2*S) := by
  have h := Kahler.hessian_absorption (A := 4*δ^2*F^2*g^2) (x := b.y/2) (y := b.x/2)
    (by norm_num : (0:ℝ) < 1/4) (by positivity) b.pure b.mixed
    (by linarith only [b.purePair]) (by linarith only [b.mixedPair])
  have hf' : F^2 ≤ B^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hf 2
  rw [← div_le_iff₀' (Real.exp_pos _), b.chain, b.timeIdentity, b.lapIdentity, b.wedge]
  linarith only [h, b.equation, b.lowerOrder,
    mul_le_mul_of_nonneg_left hf' (by positivity : 0 ≤ δ^2*g^2)]

namespace Slice
open MeasureTheory

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] (a : Slice X)

def first (p δ : ℝ) (v : X → ℝ) : ℝ :=
  ∫ x, (a.u δ x)^p * v x ∂a.μ

def second (p δ : ℝ) : ℝ := ∫ x, (a.u δ x)^(p-1) * a.R x ^ 2 ∂a.μ

/-- The spatial estimate in (4.158). G includes p(p−1) and H includes
the multiplier p u^(p-1) exp(δ F²). L is the signed last term. -/
def EnergyTest (p δ B C d G H W L : ℝ) : Prop :=
  d ≤ -G/2 - 3/4*H - rate p δ B * a.dissipation p δ +
    C * a.first p δ a.R - W + L

/-- (4.159)–(4.163). The constant C is a common upper bound after
absorbing factors depending on p, δ and B. -/
structure Parts (p δ C G H W L : ℝ) where
  grad : ℝ
  weight : ℝ
  lap : ℝ
  g_nonneg : 0 ≤ G
  h_nonneg : 0 ≤ H
  integration : L = -grad - weight - lap
  grad_bound : -grad ≤ G/16 + C * a.second p δ
  weight_bound : -weight ≤ C * a.first p δ a.R
  lap_bound : -lap ≤ H/4 + C * a.second p δ
  wedge_bound : -W ≤ G/16 + H/8 + C * a.first p δ a.Q

variable [CompactSpace X] [BorelSpace X]

private theorem int {v : X → ℝ} (hv : Continuous v) : Integrable v a.μ :=
  hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem mixed_eq (hp : 1 < p) :
    mixed a.μ p (a.u δ) a.R a.Q = a.first p δ a.R + a.second p δ + a.first p δ a.Q := by
  have hu := (a.contU (δ := δ)).rpow_const (p := p) (fun _ => Or.inr (zero_le_one.trans hp.le))
  have hu' := (a.contU (δ := δ)).rpow_const (p := p-1) (fun _ => Or.inr (sub_nonneg.mpr hp.le))
  have hi := a.int (hu.mul a.contR)
  have hj := a.int (hu'.mul (a.contR.pow 2))
  have hk := a.int (hu.mul a.contQ)
  unfold mixed first second
  exact (integral_add' (hi.add hj) hk).trans (congrArg (· + _) (integral_add' hi hj))

/-- Sum of the two signed tests. The remaining Dirichlet and Hessian
contributions have the favorable signs in (4.164). -/
theorem evolution_of_parts {d G H W L : ℝ}
    (hp : 1 < p) (hC : 0 ≤ C) (ht : a.EnergyTest p δ B C d G H W L)
    (b : a.Parts p δ C G H W L) : a.Evolution p δ B (2*C) d := by
  have hq : 0 ≤ a.first p δ a.Q :=
    integral_nonneg fun x => mul_nonneg (Real.rpow_nonneg (a.u_nonneg x) _) (a.q_nonneg x)
  unfold Evolution
  rw [a.mixed_eq hp]
  unfold EnergyTest at ht
  linarith only [ht, b.integration, b.g_nonneg, b.h_nonneg, b.grad_bound,
    b.weight_bound, b.lap_bound, b.wedge_bound, mul_nonneg hC hq]

/-- Multiplier in the spatial test following (4.157). -/
def multiplier (p δ : ℝ) (x : X) : ℝ :=
  p * (a.u δ x) ^ (p-1) * Real.exp (δ * a.F x ^ 2)

def tested (p δ : ℝ) (v : X → ℝ) : ℝ :=
  ∫ x, a.multiplier p δ x * v x ∂a.μ

omit [CompactSpace X] [BorelSpace X] in
open Static.Pressure in
/-- Normalization shared by both signed density fluxes. -/
theorem tested_eq_testPair (v : X → ℝ) :
    a.tested p δ v =
      p * testPair a.μ p (a.u δ) (fun x => Real.exp (δ * a.F x ^ 2)) v := by
  simp only [tested, multiplier, testPair, mul_assoc, integral_const_mul]

def source (p δ : ℝ) (z : X → ℝ) (x : X) : ℝ :=
  p * (a.u δ x) ^ (p-1) * (z x + 1 / (2*(p-1)) * a.g x * a.u δ x)

omit [CompactSpace X] [BorelSpace X] in
/-- Apply the volume-form correction from (4.44) at a point. -/
theorem source_le {z H W S : X → ℝ} (x : X) (hp : 1 < p) (hf : |a.F x| ≤ B)
    (b : Bochner (a.F x) (a.g x) (a.R x) δ C (z x) (H x) (W x) (S x)) :
    a.source p δ z x ≤
      -(3/4) * (a.multiplier p δ x * H x) -
      rate p δ B * (a.u δ x ^ p * a.g x) +
      p*C * (a.u δ x ^ p * a.R x) - a.multiplier p δ x * W x +
      2 * (a.multiplier p δ x * S x) := by
  have hu : a.u δ x ^ (p-1) * a.u δ x = a.u δ x ^ p := by
    rw [← Real.rpow_add_one' (a.u_nonneg x) (by linarith : p-1+1 ≠ 0), sub_add_cancel]
  have h := mul_le_mul_of_nonneg_left (b.source hf)
    (mul_nonneg (zero_le_one.trans hp.le) (Real.rpow_nonneg (a.u_nonneg (δ := δ) x) (p-1)))
  unfold source multiplier rate
  rw [← hu]
  unfold u at h ⊢
  linarith only [h]

/-- Given (4.44) and the pointwise geometric identities, obtain (4.158).
The volume contribution C₀ is kept distinct from the pointwise bound C. -/
theorem test_of_bochner {z H W S : X → ℝ} {d G C₀ : ℝ}
    (hp : 1 < p) (hf : ∀ x, |a.F x| ≤ B)
    (hz : Continuous z) (hh : Continuous H) (hw : Continuous W) (hs : Continuous S)
    (b : ∀ x, Bochner (a.F x) (a.g x) (a.R x) δ C (z x) (H x) (W x) (S x))
    (volume : d ≤ -G/2 + C₀ * a.first p δ a.R + ∫ x, a.source p δ z x ∂a.μ) :
    a.EnergyTest p δ B (C₀+p*C) d G (a.tested p δ H) (a.tested p δ W) (2*a.tested p δ S) := by
  have hu := (a.contU (δ := δ)).rpow_const (p := p) (fun _ => Or.inr (zero_le_one.trans hp.le))
  have hu' := (a.contU (δ := δ)).rpow_const (p := p-1) (fun _ => Or.inr (sub_nonneg.mpr hp.le))
  have hm : Continuous (a.multiplier p δ) :=
    (continuous_const.mul hu').mul (continuous_const.mul (a.contF.pow 2)).rexp
  have hi : Integrable (a.source p δ z) a.μ :=
    a.int ((continuous_const.mul hu').mul
      (hz.add ((continuous_const.mul a.contG).mul a.contU)))
  have i₁ := (a.int (hm.mul hh)).const_mul (-(3/4))
  have i₂ := (a.int (hu.mul a.contG)).const_mul (rate p δ B)
  have i₃ := (a.int (hu.mul a.contR)).const_mul (p*C)
  have i₄ := a.int (hm.mul hw)
  have i₅ := (a.int (hm.mul hs)).const_mul 2
  have hb := integral_mono hi ((((i₁.sub i₂).add i₃).sub i₄).add i₅)
    (fun x => a.source_le x hp (hf x) (b x))
  rw [integral_add' _ i₅, integral_sub' _ i₄, integral_add' _ i₃, integral_sub' i₁ i₂,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul] at hb
  · simp only [Pi.mul_apply] at hb
    unfold EnergyTest first dissipation tested
    unfold first at volume
    linarith only [volume, hb]
  · exact i₁.sub i₂
  · exact (i₁.sub i₂).add i₃
  · exact ((i₁.sub i₂).add i₃).sub i₄

/-- Signed terms before Young's inequality in (4.159) and (4.163).
The products are Cauchy–Schwarz bounds. The constants can include fixed
factors from the volume form, the dimension and the exponential weight. -/
structure Contractions (p δ D G H W L : ℝ) where
  grad : ℝ
  weight : ℝ
  lap : ℝ
  wedgeGrad : ℝ
  wedgeHess : ℝ
  g_nonneg : 0 ≤ G
  h_nonneg : 0 ≤ H
  integration : L = -grad - weight - lap
  integrationWedge : W = wedgeGrad + wedgeHess
  grad_sq : grad^2 ≤ 4*G*(D * a.second p δ)
  weight_abs : |weight| ≤ D * a.first p δ a.R
  lap_sq : lap^2 ≤ 4*H*(D * a.second p δ)
  wedgeGrad_sq : wedgeGrad^2 ≤ 4*G*(D * a.first p δ a.Q)
  wedgeHess_sq : wedgeHess^2 ≤ 4*H*(D * a.first p δ a.Q)

/-- Young's inequality with both Hessian and Dirichlet budgets made explicit. -/
def Contractions.parts {D G H W L : ℝ} (e : a.Contractions p δ D G H W L)
    (hd : 0 ≤ D) (hc : 24*D ≤ C) : a.Parts p δ C G H W L := by
  have hr : 0 ≤ a.first p δ a.R :=
    integral_nonneg fun x => mul_nonneg (Real.rpow_nonneg (a.u_nonneg x) _) (a.r_nonneg x)
  have hq : 0 ≤ a.first p δ a.Q :=
    integral_nonneg fun x => mul_nonneg (Real.rpow_nonneg (a.u_nonneg x) _) (a.q_nonneg x)
  have hy : 0 ≤ a.second p δ :=
    integral_nonneg fun x => mul_nonneg (Real.rpow_nonneg (a.u_nonneg x) _) (sq_nonneg _)
  have hG := e.g_nonneg
  have hH := e.h_nonneg
  refine ⟨e.grad, e.weight, e.lap, hG, hH, e.integration, ?_, ?_, ?_, ?_⟩
  · have hh := complete_square (a := G/16) (b := 16*D*a.second p δ) (z := e.grad)
      (by linarith only [e.grad_sq]) (by positivity) (by positivity)
    linarith only [hh, mul_le_mul_of_nonneg_right (show 16*D ≤ C by linarith) hy]
  · exact (neg_le_abs _).trans (e.weight_abs.trans
      (mul_le_mul_of_nonneg_right (by linarith) hr))
  · have hh := complete_square (a := H/4) (b := 4*D*a.second p δ) (z := e.lap)
      (by linarith only [e.lap_sq]) (by positivity) (by positivity)
    linarith only [hh, mul_le_mul_of_nonneg_right (show 4*D ≤ C by linarith) hy]
  · have h₁ := complete_square (a := G/16) (b := 16*D*a.first p δ a.Q) (z := e.wedgeGrad)
      (by linarith only [e.wedgeGrad_sq]) (by positivity) (by positivity)
    have h₂ := complete_square (a := H/8) (b := 8*D*a.first p δ a.Q) (z := e.wedgeHess)
      (by linarith only [e.wedgeHess_sq]) (by positivity) (by positivity)
    linarith only [h₁, h₂, e.integrationWedge, mul_le_mul_of_nonneg_right hc hq]

/-- Direct entry from the geometric inputs to the evolution inequality
used by weighted. The resulting coefficient is independent of K and of
the pressure approximant, as required by the order of choices. -/
theorem evolution_of_bochner {z H W S : X → ℝ} {d G C₀ D : ℝ}
    (hp : 1 < p) (hf : ∀ x, |a.F x| ≤ B) (hd : 0 ≤ D)
    (hz : Continuous z) (hh : Continuous H) (hw : Continuous W) (hs : Continuous S)
    (b : ∀ x, Bochner (a.F x) (a.g x) (a.R x) δ C (z x) (H x) (W x) (S x))
    (volume : d ≤ -G/2 + C₀ * a.first p δ a.R + ∫ x, a.source p δ z x ∂a.μ)
    (ibp : a.Contractions p δ D G (a.tested p δ H) (a.tested p δ W) (2*a.tested p δ S)) :
    a.Evolution p δ B (2 * max (C₀+p*C) (24*D)) d := by
  have ht := a.test_of_bochner hp hf hz hh hw hs b volume
  have hr : 0 ≤ a.first p δ a.R :=
    integral_nonneg fun x => mul_nonneg (Real.rpow_nonneg (a.u_nonneg x) _) (a.r_nonneg x)
  apply a.evolution_of_parts hp ((show 0 ≤ 24*D by positivity).trans (le_max_right _ _))
    _ (Contractions.parts a ibp hd (le_max_right _ _))
  unfold EnergyTest at ht ⊢
  linarith only [ht, mul_le_mul_of_nonneg_right (le_max_left (C₀+p*C) (24*D)) hr]

end Slice
end PCF.ContinuationEstimates.Pressure
