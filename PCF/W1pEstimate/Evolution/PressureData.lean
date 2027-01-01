module

public import PCF.W1pEstimate.Evolution.Pressure
public import PCF.W1pEstimate.Evolution.Potential
public import PCF.W1pEstimate.Static.Pressure
import Mathlib.Tactic.Linarith

/-! # Choosing exponents before the pressure approximation scale

The order of choices in Cheng–Tian §4.1.

The coefficient of the density moment is chosen before K. The trace
coefficient may depend on K and on the smoothing radius. We record a
separate tolerance for the potential estimates.
-/
@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.Pressure
open MeasureTheory Set
open PCF.ContinuationEstimates.Static.Pressure (tolerance tolerance_pos)

structure Parameters where
  n : ℝ
  B : ℝ
  p : ℝ
  δ : ℝ
  V : ℝ
  curvature : ℝ
  bochner : ℝ
  contraction : ℝ
  density : ℝ
  D : ℝ
  grad : Potential.GradientData
  lap : Potential.TraceData
  volume : 0 ≤ V
  dimension : 1 ≤ n
  nonneg : 0 ≤ B
  large : 2 ≤ p
  good : Good B p δ
  contractions : 0 ≤ contraction
  density_nonneg : 0 ≤ density
  error : 0 ≤ D
  grad_order : 1/(2*(n*(p+1)-1)) ≤ grad.δ/2

namespace Parameters
variable (b : Parameters)

def C : ℝ := 2 * max (b.curvature + b.p*b.bochner) (24*b.contraction)
def A : ℝ := 4 * Static.Pressure.cost b.p (2*b.density) (1/8)
def K : ℝ := threshold b.p b.C b.δ b.B b.A
def γ : ℝ := exponent b.n b.p
def order : ℝ := b.n*(b.p+1)
def η : ℝ :=
  (Static.Potential.uniform_tolerance b.order (b.lap.C₆ b.order) b.grad.D).choose
def allowance : ℝ := min b.η (tolerance b.K b.D)

theorem C_nonneg : 0 ≤ b.C := mul_nonneg (by norm_num)
  ((mul_nonneg (by norm_num) b.contractions).trans (le_max_right _ _))

theorem A_nonneg : 0 ≤ b.A := mul_nonneg (by norm_num)
  (Static.Pressure.cost_nonneg (mul_nonneg (by norm_num) b.density_nonneg) (by norm_num))

theorem p_pos : 0 < b.p := zero_lt_one.trans b.good.large

theorem order_large : 1 < b.order :=
  (lt_add_of_pos_left 1 b.p_pos).trans_le
    (le_mul_of_one_le_left (by linarith [b.p_pos]) b.dimension)

theorem order_two : 2 ≤ b.order :=
  (show 2 ≤ b.p+1 by linarith [b.large]).trans
    (le_mul_of_one_le_left (by linarith [b.p_pos]) b.dimension)

theorem allowance_pos : 0 < b.allowance :=
  lt_min (Static.Potential.uniform_tolerance b.order (b.lap.C₆ b.order) b.grad.D).choose_spec.1
    (tolerance_pos threshold_two b.error)

/-- Thus a mollification constant computed with tolerance one already
works before the choice of the actual tolerance. -/
theorem allowance_le_one : b.allowance ≤ 1 := by
  apply (min_le_right b.η (tolerance b.K b.D)).trans
  have hk : 2 ≤ b.K := threshold_two
  have hd := b.error
  have hk' : 0 < b.K := by linarith
  unfold tolerance
  exact (div_le_iff₀ (by positivity)).mpr (by nlinarith)

/-- The same error bound suffices for (4.56), (4.57) and the corrected
pressure absorption after (4.99). -/
theorem small {e : ℝ} (he₀ : 0 ≤ e) (he : e ≤ b.allowance) :
    let S := b.allowance + e
    4*(b.order-1)*S^2 + 2*S < 1/4 ∧ 4*S^2*b.grad.D ≤ 1 ∧
      8*b.lap.C₆ b.order*b.order^2/(b.order-1)*S^2 ≤ 1/2 := by
  have ht : b.allowance ≤ b.η := min_le_left _ _
  exact (Static.Potential.uniform_tolerance b.order (b.lap.C₆ b.order) b.grad.D).choose_spec.2 _
    (add_nonneg b.allowance_pos.le he₀) (show b.allowance + e ≤ 2 * b.η by linarith)

/-- One radius for all times, with both smallness requirements. -/
theorem radius {w : ℝ → ℝ} (hw : Modulus w) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ r ∈ Ioo 0 ρ, w r ≤ b.allowance :=
  hw.radius b.allowance_pos hρ

end Parameters

/-- Data allowed to depend on the chosen radius. M includes removal of the
bounded exponential in the potential test u = exp(H) (n+Δ₀φ). -/
structure Costs where
  trace : ℝ
  M : ℝ
  lap : Potential.Coefficients
  C : ℝ
  trace_nonneg : 0 ≤ trace
  M_nonneg : 0 ≤ M
  constant : 0 ≤ C

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] {b : Parameters}
  {a : Slice X} {d : ℝ}

/-- (4.149)–(4.163) before applying the estimates. The balance is the
differentiated, integrated equation. No gradient bound is requested. -/
structure FlowTest (b : Parameters) (a : Slice X) (d : ℝ) where
  z : X → ℝ
  H : X → ℝ
  W : X → ℝ
  S : X → ℝ
  G : X → ℝ
  v : X → ℝ
  R : X → ℝ
  cz : Continuous z
  ch : Continuous H
  cw : Continuous W
  cs : Continuous S
  cg : Continuous G
  cv : Continuous v
  cr : Continuous R
  dirichlet : ∀ x, 0 ≤ G x
  gram : ∀ x, v x ^ 2 ≤ G x * a.g x
  curvature : ∀ x, R x ≤ b.curvature * a.R x
  pointwise : ∀ x, Bochner (a.F x) (a.g x) (a.R x) b.δ b.bochner (z x) (H x) (W x) (S x)
  balance : d + (∫ x, a.dirichlet b.p b.δ G x ∂a.μ) ≤
      ∫ x, b.p*(a.u b.δ x)^(b.p-1)*(z x - v x) + (a.u b.δ x)^b.p * R x ∂a.μ
  parts : a.Contractions b.p b.δ b.contraction (∫ x, a.dirichlet b.p b.δ G x ∂a.μ)
    (a.tested b.p b.δ H) (a.tested b.p b.δ W) (2*a.tested b.p b.δ S)

variable [CompactSpace X] [BorelSpace X]

theorem FlowTest.evolution (h : FlowTest b a d) (hf : ∀ x, |a.F x| ≤ b.B) :
    a.Evolution b.p b.δ b.B b.C d :=
  a.evolution_of_bochner b.good.large hf b.contractions h.cz h.ch h.cw h.cs h.pointwise
    (a.volume_of_balance b.large h.cz h.cg h.cv h.cr h.dirichlet h.gram h.curvature h.balance)
    h.parts

def Costs.A₀ (k : Costs) (b : Parameters) := 4 * Static.Pressure.cost b.p (3*k.trace) (1/8)

theorem Costs.A₀_nonneg (k : Costs) (b : Parameters) : 0 ≤ k.A₀ b :=
  mul_nonneg (by norm_num) (Static.Pressure.cost_nonneg
    (mul_nonneg (by norm_num) k.trace_nonneg) (by norm_num))

theorem static_of_near {w : ℝ → ℝ} {r : ℝ} {P : X → ℝ} {k : Costs} (hw : Modulus w)
    (hr : 0 < r) (hw' : w r ≤ b.allowance) (hp : Continuous P)
    (near : Near w b.allowance P)
    (test : Static.Pressure.MollifiedTest a.μ b.p b.K b.D k.trace b.density w r P a.Q a.R a.g) :
    a.Static b.p b.K (k.A₀ b) b.A 0 := by
  have h : b.allowance ≤ tolerance b.K b.D := min_le_right _ _
  obtain ⟨v, cv, mv, ev⟩ := near
  unfold Slice.Static
  rw [add_zero]
  exact Static.Pressure.of_near b.good.large threshold_two b.error k.trace_nonneg
    b.density_nonneg hw hr (hw'.trans h) hp a.contQ a.contR a.contG a.q_nonneg a.r_nonneg
    a.g_nonneg ⟨v, cv, mv, fun x => (ev x).trans_le h⟩ test

end PCF.ContinuationEstimates.Pressure
