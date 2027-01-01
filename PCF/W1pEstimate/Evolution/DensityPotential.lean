module

public import Kahler.EvolvingGradient
public import PCF.W1pEstimate.Evolution.TimeIntegral
public import PCF.W1pEstimate.Static.PressureMixed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The evolving density in moving normal coordinates, (4.149)–(4.157)

The normal metric s.g₀ moves and the diagonal metric s.g is fixed.
Hence F is s.reverseLogDensity. All contractions and time derivatives
are computed in this same chart. The mixed term W has the sign required
by Pressure.Bochner.wedge, opposite to Static.Pressure.mixedTrace.
-/
@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.Pressure
open Kahler ComplexHessian TimeIntegral MeasureTheory Set Filter
open scoped Topology ComplexOrder

structure DensityChart (ι E : Type*) [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (t m : ℝ) where
  s : NormalPair ι E
  u : ℝ → E → ℂ
  P : E → ℂ
  at_u : u t = s.b
  smooth : ContDiffAt ℝ 4 (Function.uncurry u) (t,s.x)
  regular : ContDiffAt ℝ 3 s.reverseLogDensity s.x
  pressure : ContDiffAt ℝ 3 P s.x
  flow : ∀ᶠ y in 𝓝 s.x, HasDerivAt (fun r => u r y) (s.reverseLogDensity y + P y) t
  poisson : s.normalLap P = m - (s.ricci s.g).trace.re

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {t m C B δ K : ℝ}

namespace DensityChart
variable (c : DensityChart ι E t m)

def log (r : ℝ) := (c.s.evolvingLog c.u r c.s.x).re
def gradient := c.s.evolvingNorm c.u (c.s.evolvingLog c.u)
def test := c.s.evolvingTest c.u
def lap (δ : ℝ) := c.s.normalLap (c.s.weightedNorm δ c.s.reverseLogDensity c.s.reverseLogDensity)
def heat (δ : ℝ) := deriv (c.test δ) t - c.lap δ

def H := c.s.mixedEnergy c.s.reverseLogDensity
def W := -Static.Pressure.mixedTrace c.s c.s.reverseLogDensity c.P
def S := c.s.normalPairing c.s.reverseLogDensity (c.s.complexLap c.P)

theorem at_log : c.log t = (c.s.reverseLogDensity c.s.x).re := by
  rw [log, c.s.evolvingLog_eq c.at_u]

theorem at_gradient : c.gradient t = (c.s.normSq c.s.reverseLogDensity c.s.x).re := by
  rw [gradient, c.s.evolvingNorm_eq _ c.at_u, c.s.evolvingLog_eq c.at_u]

theorem d_log : HasDerivAt c.log
    (c.s.normalLap c.s.reverseLogDensity + c.s.normalLap c.P) t := by
  rw [← c.s.normalLap_add c.s.smooth_reverse (c.pressure.of_le (by norm_num))]
  exact c.s.d_densityLog_re c.at_u (c.smooth.of_le (by norm_num)) c.flow

theorem d_test (δ : ℝ) :
    HasDerivAt (c.test δ) (Real.exp (δ*(c.s.reverseLogDensity c.s.x).re^2) *
      (2*δ*(c.s.reverseLogDensity c.s.x).re *
        (c.s.normalLap c.s.reverseLogDensity + c.s.normalLap c.P) *
          (c.s.normSq c.s.reverseLogDensity c.s.x).re + deriv c.gradient t)) t := by
  rw [← c.s.normalLap_add c.s.smooth_reverse (c.pressure.of_le (by norm_num))]
  exact c.s.d_evolvingTest c.at_u c.smooth c.flow δ

/-- (4.150). The two Hessian contractions here come from differentiating
the inverse metric before the flow velocity is split into F and P. -/
theorem d_gradient :
    HasDerivAt c.gradient
      (-c.s.contract c.s.reverseLogDensity (gram c.s.X c.s.Y c.s.reverseLogDensity c.s.x) -
        c.s.contract c.s.reverseLogDensity (gram c.s.X c.s.Y c.P c.s.x) +
        2*c.s.normalPairing c.s.reverseLogDensity (c.s.complexLap (c.s.reverseLogDensity+c.P))) t := by
  have h := c.s.d_densityNorm (v := c.s.reverseLogDensity+c.P) c.at_u c.smooth c.flow
  rw [c.s.gram_add c.s.smooth_reverse (c.pressure.of_le (by norm_num)), NormalPair.contract,
    Matrix.mul_add, Matrix.trace_add, Complex.add_re, neg_add, ← sub_eq_add_neg] at h
  exact h

/-- (4.151). The density Hessian occurs with the same sign as in d_gradient. -/
theorem lap_gradient :
    c.s.normalLap (c.s.normSq c.s.reverseLogDensity) =
      c.s.pureEnergy c.s.reverseLogDensity + c.H +
      2*c.s.normalPairing c.s.reverseLogDensity (c.s.complexLap c.s.reverseLogDensity) +
      c.s.contract c.s.reverseLogDensity (c.s.ricci c.s.g) -
      c.s.contract c.s.reverseLogDensity (gram c.s.X c.s.Y c.s.reverseLogDensity c.s.x) := by
  rw [c.s.bochner c.regular, c.s.contract_change, H]
  ring

theorem chain (δ : ℝ) :
    c.heat δ / Real.exp (δ*(c.s.reverseLogDensity c.s.x).re^2) =
      -2*δ*(c.s.normSq c.s.reverseLogDensity c.s.x).re^2 +
      2*δ*(c.s.reverseLogDensity c.s.x).re*c.s.normalLap c.P *
        (c.s.normSq c.s.reverseLogDensity c.s.x).re +
      (deriv c.gradient t - c.s.normalLap (c.s.normSq c.s.reverseLogDensity)) -
      4*δ^2*(c.s.reverseLogDensity c.s.x).re^2*(c.s.normSq c.s.reverseLogDensity c.s.x).re^2 -
      2*(2*δ*(c.s.reverseLogDensity c.s.x).re *
        c.s.cross c.s.reverseLogDensity (c.s.mixedTerm c.s.reverseLogDensity)) -
      2*(2*δ*(c.s.reverseLogDensity c.s.x).re *
        c.s.cross c.s.reverseLogDensity (c.s.pureTerm c.s.reverseLogDensity)) := by
  rw [heat, lap, sub_div, (c.d_test δ).deriv, mul_div_cancel_left₀ _ (Real.exp_pos _).ne',
    c.s.weighted_bochner δ c.regular c.s.smooth_reverse c.s.real_reverse,
    c.s.normalPairing_self, c.lap_gradient, H]
  ring

theorem wedge :
    c.s.contract c.s.reverseLogDensity (gram c.s.X c.s.Y c.P c.s.x) =
      c.s.normalLap c.P * (c.s.normSq c.s.reverseLogDensity c.s.x).re + c.W := by
  rw [W, Static.Pressure.mixedTrace_eq]
  ring

/-- A common bound on the two-sided reference Ricci tensor gives
max |m| C for |ΔP| / R and C for the negative Ricci contraction. -/
def cost (δ B C m : ℝ) := (2*δ*B + 1)*max |m| C + C

structure RicciBound (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  lower : (c.s.ricci c.s.g + (C:ℂ) • c.s.g c.s.x).PosSemidef
  upper : ((C:ℂ) • c.s.g c.s.x - c.s.ricci c.s.g).PosSemidef

theorem poisson_bound (hr : c.RicciBound C) :
    |c.s.normalLap c.P| ≤ max |m| C * (1 + Wedge.trace c.s.a) :=
  Static.Pressure.poisson_bound c.s c.poisson hr.lower hr.upper

theorem lower_order (hr : c.RicciBound C) (hδ : 0 ≤ δ)
    (hf : |(c.s.reverseLogDensity c.s.x).re| ≤ B) (hk : cost δ B C m ≤ K) :
    2*δ*(c.s.reverseLogDensity c.s.x).re*c.s.normalLap c.P *
      (c.s.normSq c.s.reverseLogDensity c.s.x).re -
      c.s.normalLap c.P * (c.s.normSq c.s.reverseLogDensity c.s.x).re -
      c.s.contract c.s.reverseLogDensity (c.s.ricci c.s.g) ≤
      K*(1+Wedge.trace c.s.a)*(c.s.normSq c.s.reverseLogDensity c.s.x).re := by
  have hB := (abs_nonneg _).trans hf
  have h₁ := c.poisson_bound hr
  have h₂ := c.s.contract_ricci_lower c.s.reverseLogDensity hr.nonneg hr.lower
  have hg := c.s.normSq_nonneg c.s.reverseLogDensity
  have h₃ : 2*δ*(c.s.reverseLogDensity c.s.x).re*c.s.normalLap c.P ≤
      (2*δ*B)*(max |m| C * (1 + Wedge.trace c.s.a)) := by
    apply (le_abs_self _).trans
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*δ)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hf (by positivity)) h₁ (abs_nonneg _)
      (by positivity)
  have h₄ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk
    (add_nonneg zero_le_one c.s.referenceTrace_nonneg)) hg
  unfold cost at h₄
  linarith only [mul_le_mul_of_nonneg_right h₃ hg, mul_le_mul_of_nonneg_right (abs_le.mp h₁).1 hg,
    h₂, h₄, mul_nonneg hr.nonneg hg]

/-- All pointwise fields of the evolution test are now contractions of
actual derivatives. The cost may be enlarged for a family of charts. -/
def bochner (hr : c.RicciBound C) (hδ : 0 ≤ δ)
    (hf : |(c.s.reverseLogDensity c.s.x).re| ≤ B) (hk : cost δ B C m ≤ K) :
    Bochner (c.s.reverseLogDensity c.s.x).re (c.s.normSq c.s.reverseLogDensity c.s.x).re
      (1+Wedge.trace c.s.a) δ K (c.heat δ) c.H c.W c.S := by
  have cross {a H : ℝ} (ha : a^2 ≤
      c.s.normalPairing c.s.reverseLogDensity c.s.reverseLogDensity *
        (c.s.normSq c.s.reverseLogDensity c.s.x).re * H) :
      (2*(2*δ*(c.s.reverseLogDensity c.s.x).re * a))^2 ≤
      4 * (4*δ^2*(c.s.reverseLogDensity c.s.x).re^2 *
        (c.s.normSq c.s.reverseLogDensity c.s.x).re^2) * H := by
    rw [c.s.normalPairing_self] at ha
    rw [← mul_assoc, mul_pow]
    exact (mul_le_mul_of_nonneg_left ha (sq_nonneg _)).trans (le_of_eq (by ring))
  refine {
    time := deriv c.gradient t
    lap := c.s.normalLap (c.s.normSq c.s.reverseLogDensity)
    hessF := c.s.contract c.s.reverseLogDensity (gram c.s.X c.s.Y c.s.reverseLogDensity c.s.x)
    hessP := c.s.contract c.s.reverseLogDensity (gram c.s.X c.s.Y c.P c.s.x)
    ric := c.s.contract c.s.reverseLogDensity (c.s.ricci c.s.g)
    timePair := c.s.normalPairing c.s.reverseLogDensity (c.s.complexLap (c.s.reverseLogDensity+c.P))
    lapPair := c.s.normalPairing c.s.reverseLogDensity (c.s.complexLap c.s.reverseLogDensity)
    J := c.s.pureEnergy c.s.reverseLogDensity
    L := c.s.normalLap c.P
    x := 2*(2*δ*(c.s.reverseLogDensity c.s.x).re *
      c.s.cross c.s.reverseLogDensity (c.s.mixedTerm c.s.reverseLogDensity))
    y := 2*(2*δ*(c.s.reverseLogDensity c.s.x).re *
      c.s.cross c.s.reverseLogDensity (c.s.pureTerm c.s.reverseLogDensity))
    chain := c.chain δ
    timeIdentity := c.d_gradient.deriv
    lapIdentity := c.lap_gradient
    equation := ?_
    wedge := c.wedge
    pure := c.s.pureEnergy_nonneg _
    mixed := c.s.mixedEnergy_nonneg _
    purePair := cross (c.s.pure_cross_le _ _)
    mixedPair := cross (c.s.mixed_cross_le _ _)
    lowerOrder := c.lower_order hr hδ hf hk
  }
  rw [c.s.pairing_lap_add _ c.regular c.pressure, add_sub_cancel_left, S]

def U (δ : ℝ) := c.s.weightedNorm δ c.s.reverseLogDensity c.s.reverseLogDensity
def A (δ : ℝ) := (c.s.normSq (c.U δ) c.s.x).re
def J (δ : ℝ) := c.s.normalPairing (c.U δ) c.s.reverseLogDensity

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] {a : ℝ → Slice X} {x : X}

/-- Equality near t is imposed on the observable values. Neither the
speed of the volume nor that of the energy is a field. -/
structure Represents (a : ℝ → Slice X) (x : X) : Prop where
  logs : (fun r => (a r).F x) =ᶠ[𝓝 t] c.log
  gradients : (fun r => (a r).g x) =ᶠ[𝓝 t] c.gradient
  trace : (a t).R x = 1 + Wedge.trace c.s.a

namespace Represents
variable {c} (h : c.Represents a x)
include h

theorem log_eq : (a t).F x = (c.s.reverseLogDensity c.s.x).re :=
  h.logs.self_of_nhds.trans c.at_log

theorem g_eq : (a t).g x = (c.s.normSq c.s.reverseLogDensity c.s.x).re :=
  h.gradients.self_of_nhds.trans c.at_gradient

theorem test_eq (δ : ℝ) : (fun r => (a r).u δ x) =ᶠ[𝓝 t] c.test δ := by
  filter_upwards [h.logs, h.gradients] with r hr hg
  rw [Slice.u, hr, hg]
  rfl

theorem u_eq (δ : ℝ) : (a t).u δ x = (c.U δ c.s.x).re := by
  rw [Slice.u, h.log_eq, h.g_eq, U, c.s.weightedNorm_re _ _ c.s.real_reverse.self_of_nhds]

theorem curvature (hr : c.RicciBound C) (hk : max |m| C ≤ K) :
    speed (fun r => (a r).F) t x - c.s.normalLap c.s.reverseLogDensity ≤ K * (a t).R x := by
  rw [speed, (c.d_log.congr_of_eventuallyEq h.logs).deriv, add_sub_cancel_left, h.trace]
  exact ((le_abs_self _).trans (c.poisson_bound hr)).trans
    (mul_le_mul_of_nonneg_right hk (add_nonneg zero_le_one c.s.referenceTrace_nonneg))

def pointwise (hr : c.RicciBound C) (hδ : 0 ≤ δ)
    (hf : |(a t).F x| ≤ B) (hk : cost δ B C m ≤ K) :
    Bochner ((a t).F x) ((a t).g x) ((a t).R x) δ K
      (speed (fun r => (a r).u δ) t x - c.lap δ) c.H c.W c.S := by
  rw [speed, (h.test_eq δ).deriv_eq, h.log_eq, h.g_eq, h.trace]
  rw [h.log_eq] at hf
  exact c.bochner hr hδ hf hk

end Represents

variable {ν : Measure X} {I : Set ℝ}

/-- Joint continuity of velocities on interior time intervals suffices
for the moving moment. Their existence is proved in each local chart. -/
theorem moving_of_charts
    (h : Family ν (fun r => (a r).μ) (fun r => (a r).u δ) (fun r => (a r).F) I)
    (cu : ContinuousOn (Function.uncurry (speed (fun r => (a r).u δ)))
      (_root_.interior I ×ˢ univ))
    (cf : ContinuousOn (Function.uncurry (speed (fun r => (a r).F)))
      (_root_.interior I ×ˢ univ))
    (charts : ∀ r ∈ _root_.interior I, ∀ x, ∃ q : DensityChart ι E r m, q.Represents a x) :
    Moving ν (fun r => (a r).μ) (fun r => (a r).u δ) (fun r => (a r).F) I where
  toFamily := h
  velocity := cu
  variation := cf
  diff r hr y := by
    obtain ⟨q, hq⟩ := charts r hr y
    exact ((q.d_test δ).congr_of_eventuallyEq (hq.test_eq δ)).differentiableAt
  diffLog r hr y := by
    obtain ⟨q, hq⟩ := charts r hr y
    exact (q.d_log.congr_of_eventuallyEq hq.logs).differentiableAt

variable [CompactSpace X] [BorelSpace X] [IsFiniteMeasure ν] {b : Parameters}

/-- The moment evolution now requires only the spatial Green data and
signed contraction tests in addition to chart compatibility and regularity.
The Bochner and volume source fields are derived from the same Ricci bounds. -/
theorem flow_of_charts (q : X → DensityChart ι E t m)
    (h : Moving ν (fun r => (a r).μ) (fun r => (a r).u b.δ) (fun r => (a r).F) I)
    (ht : t ∈ _root_.interior I) (matchesSlice : ∀ y, (q y).Represents a y)
    (hr : ∀ y, (q y).RicciBound C) (hf : ∀ y, |(a t).F y| ≤ b.B)
    (hc : max |m| C ≤ b.curvature) (hk : cost b.δ b.B C m ≤ b.bochner)
    (g : Spatial (a t).μ ((a t).u b.δ) (fun y => (q y).lap b.δ)
      (fun y => (q y).s.normalLap (q y).s.reverseLogDensity)
      (fun y => (q y).A b.δ) (a t).g (fun y => (q y).J b.δ))
    (ch : Continuous (fun y => (q y).H)) (cw : Continuous (fun y => (q y).W))
    (cs : Continuous (fun y => (q y).S))
    (parts : (a t).Contractions b.p b.δ b.contraction
      (∫ y, (a t).dirichlet b.p b.δ (fun x => (q x).A b.δ) y ∂(a t).μ)
      ((a t).tested b.p b.δ (fun y => (q y).H))
      ((a t).tested b.p b.δ (fun y => (q y).W))
      (2*(a t).tested b.p b.δ (fun y => (q y).S))) :
    ∃ d, HasDerivAt (fun j => (a j).energy b.p b.δ) d t ∧ Nonempty (FlowTest b (a t) d) :=
  flow_of_green h ht g ch cw cs (fun y => (matchesSlice y).curvature (hr y) hc)
    (fun y => (matchesSlice y).pointwise (hr y) b.good.positive.le (hf y) hk) parts

end DensityChart
end PCF.ContinuationEstimates.Pressure
