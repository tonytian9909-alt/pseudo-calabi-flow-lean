module

public import Kahler.TimeIntegral
public import PCF.W1pEstimate.Evolution.ForwardPotential
public import PCF.W1pEstimate.Evolution.PressureData
public import PCF.W1pEstimate.Evolution.SmallF
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # From local velocities to the evolving moments in §4

The spatial terms use the two Green identities for u and F. The
differentiation of the test and log volume can be checked separately at
each point in a fixed chart. Joint continuity on the interior is the
only control of the velocities needed to differentiate the moments.
-/
@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates
open Kahler Kahler.TimeIntegral MeasureTheory Set Filter
open scoped Topology

namespace Potential
open Static.Potential

/-- A single fixed chart for differentiating at time t. A chart need
only represent the trajectory on a neighborhood of that time. -/
structure TimeChart (n : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t R₀ : ℝ) where
  s : NormalPair (Fin n) E
  u : ℝ → E → ℂ
  P : E → ℂ
  at_u : u t = s.u
  smooth : ContDiffAt ℝ 3 (Function.uncurry u) (t,s.x)
  pressure : ContDiffAt ℝ 2 P s.x
  flow : ∀ᶠ y in 𝓝 s.x, HasDerivAt (fun r => u r y) (s.F y + P y) t
  poisson : s.lap P = R₀ - s.traceRicci

namespace TimeChart
variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {t R₀ : ℝ} (c : TimeChart n E t R₀)

def curve := GradientCurve.of_velocity c.at_u c.smooth c.pressure c.flow c.poisson

def log (r : ℝ) := (c.s.logRatio c.u r c.s.x).re

theorem d_log : HasDerivAt c.log (c.s.lap c.s.F + (R₀ - c.s.traceRicci)) t :=
  c.curve.volume

theorem gradient_diff (b : GradientWeight) (K : ℝ) :
    DifferentiableAt ℝ (c.curve.test b K) t :=
  ((c.curve.d_exponent b).exp.mul (c.curve.d_gradient.add_const K)).differentiableAt

theorem trace_diff (l : ℝ) : DifferentiableAt ℝ (Forward.test c.s l c.u) t :=
  ((Forward.d_weight c.s l c.at_u c.smooth c.pressure c.flow c.poisson).exp.mul
    (Forward.d_trace c.s c.smooth c.pressure c.flow)).differentiableAt

variable {X : Type*} {v F : ℝ → X → ℝ} {x : X}

/-- Identify the lower order term in the volume derivative. -/
theorem log_source (hF : (fun j => F j x) =ᶠ[𝓝 t] c.log) :
    speed F t x - c.s.lap c.s.F = R₀ - c.s.traceRicci := by
  rw [speed, (c.d_log.congr_of_eventuallyEq hF).deriv, add_sub_cancel_left]

theorem gradient_heat (b : GradientWeight) (K : ℝ)
    (hv : (fun j => v j x) =ᶠ[𝓝 t] c.curve.test b K) :
    speed v t x - c.s.lap (b.test c.s K) =
      c.curve.operator b K * Real.exp (b.H (c.s.phi c.s.x).re (c.s.F c.s.x).re) := by
  rw [speed, hv.deriv_eq, GradientCurve.operator, div_mul_cancel₀ _ (Real.exp_pos _).ne']

theorem trace_heat (l : ℝ)
    (hv : (fun j => v j x) =ᶠ[𝓝 t] Forward.test c.s l c.u) :
    speed v t x - c.s.lap (c.s.forwardTest (Forward.exponent c.s l)) =
      Forward.operator c.s l c.u t *
        Real.exp (Forward.H l (c.s.phi c.s.x).re (c.s.F c.s.x).re) := by
  rw [speed, hv.deriv_eq, Forward.operator, div_mul_cancel₀ _ (Real.exp_pos _).ne']

variable (b : GradientWeight) {p P₀ : ℝ}

/-- The exact pointwise integrand needed by Balance.tested, before
multiplication by v^(p-1). The log-volume contribution has the 1/p
factor from the differentiated moment. -/
theorem gradient_source (K : ℝ)
    (hv : (fun j => v j x) =ᶠ[𝓝 t] c.curve.test b K)
    (hF : (fun j => F j x) =ᶠ[𝓝 t] c.log)
    (ha : |(c.s.phi c.s.x).re| ≤ b.A) (hf : |(c.s.F c.s.x).re| ≤ b.B)
    (hP : |(c.P c.s.x).re| ≤ P₀) (hn : 0 < n) (hp : 1 ≤ p) (hk : 2 ≤ K)
    (hr : ∀ i, |(c.s.ricci c.s.g₀ i i).re| ≤ b.ric) (hcurv : c.s.curvatureLower b.R) :
    speed v t x - c.s.lap (b.test c.s K) +
      ((speed F t x - c.s.lap c.s.F)/p)*v t x ≤
      Real.exp (b.H (c.s.phi c.s.x).re (c.s.F c.s.x).re) *
        (2*c.s.normalPairing c.s.phi c.P - Wedge.trace c.s.a/2 +
          ((c.s.normSq c.s.phi c.s.x).re+K) *
            (linearCost b P₀ R₀ n + b.gain n * K^((n:ℝ)⁻¹) -
              c.s.movingPairing c.s.phi c.s.phi - b.δ*c.s.movingPairing c.s.F c.s.F -
              b.damping n * (v t x)^((n:ℝ)⁻¹))) := by
  have h := c.curve.local_estimate b K ha hf hP hn hp hk (c.s.traceRicci_bound hr) hcurv
  have he : v t x = Real.exp (b.H (c.s.phi c.s.x).re (c.s.F c.s.x).re) *
      ((c.s.normSq c.s.phi c.s.x).re+K) := by
    have h' : v t x = c.curve.test b K t := hv.self_of_nhds
    rw [h', GradientCurve.test, GradientCurve.exponent, GradientCurve.gradient, c.curve.at_phi,
      c.curve.at_F]
  rw [c.gradient_heat b K hv, c.log_source hF, he]
  apply le_trans _ (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le)
  exact le_of_eq (by ring)

/-- For the forward trace, the volume source costs |R₀| on the linear
term and ric on the inverse trace, exactly the reservation in TraceData. -/
theorem trace_source (l : ℝ)
    (hv : (fun j => v j x) =ᶠ[𝓝 t] Forward.test c.s l c.u)
    (hF : (fun j => F j x) =ᶠ[𝓝 t] c.log)
    (ha : |(c.s.phi c.s.x).re| ≤ b.A) (hf : |(c.s.F c.s.x).re| ≤ b.B)
    (hP : |(c.P c.s.x).re| ≤ P₀) (hp : 1 ≤ p)
    (hr : ∀ i, |(c.s.ricci c.s.g₀ i i).re| ≤ b.ric) (hcurv : c.s.curvatureLower b.R)
    (large : 2*b.A+2*b.B*b.ric+b.R ≤ l/2) :
    speed v t x - c.s.lap (c.s.forwardTest (Forward.exponent c.s l)) +
      ((speed F t x - c.s.lap c.s.F)/p)*v t x ≤
      Real.exp (Forward.H l (c.s.phi c.s.x).re (c.s.F c.s.x).re) *
        (c.s.normalLap c.P + c.s.scalarBase + Wedge.trace c.s.a *
          (Forward.sourceCost l b P₀ R₀ n + |R₀| - (l/2-b.ric)*Wedge.trace c.s.w -
            2*c.s.movingPairing c.s.phi c.s.phi - 2*c.s.movingPairing c.s.F c.s.F)) := by
  have h := Forward.local_estimate c.s l b c.at_u c.smooth c.pressure c.flow c.poisson
    ha hf hP hr hcurv large
  have he : v t x = Real.exp (Forward.H l (c.s.phi c.s.x).re (c.s.F c.s.x).re) *
      Wedge.trace c.s.a := by
    have h' : v t x = Forward.test c.s l c.u t := hv.self_of_nhds
    rw [h', Forward.test, Forward.weight_at _ _ c.at_u, c.s.forwardAt_eq c.at_u]
  have hs : (R₀-c.s.traceRicci)/p ≤ |R₀| + b.ric*Wedge.trace c.s.w := by
    apply (div_le_iff₀ (zero_lt_one.trans_le hp)).mpr
    have hh := (abs_sub R₀ c.s.traceRicci).trans (add_le_add le_rfl (c.s.traceRicci_bound hr))
    exact ((le_abs_self _).trans hh).trans
      (le_mul_of_one_le_right ((abs_nonneg _).trans hh) hp)
  rw [c.trace_heat l hv, c.log_source hF, he, mul_comm (Forward.operator _ _ _ _),
    mul_left_comm ((R₀-c.s.traceRicci)/p), ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  linarith only [h, mul_le_mul_of_nonneg_right hs c.s.referenceTrace_nonneg]

end TimeChart
end Potential

variable {X : Type*} [MeasurableSpace X] [MetricSpace X]
  {ν : Measure X} {μ : ℝ → Measure X} {v F : ℝ → X → ℝ} {I : Set ℝ}
  {p s T t : ℝ}

namespace Potential

/-- The local test may be the weighted gradient or the weighted forward
trace. The respective inputs to hd are TimeChart.gradient_diff and
TimeChart.trace_diff. The choices of chart need not be continuous. -/
theorem moving_of_charts {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R₀ : ℝ} (a : Family ν μ v F I)
    (cv : ContinuousOn (Function.uncurry (speed v)) (interior I ×ˢ univ))
    (cf : ContinuousOn (Function.uncurry (speed F)) (interior I ×ˢ univ))
    (test : ∀ {r : ℝ}, TimeChart n E r R₀ → ℝ → ℝ)
    (hd : ∀ {r : ℝ} (c : TimeChart n E r R₀), DifferentiableAt ℝ (test c) r)
    (charts : ∀ r ∈ interior I, ∀ x, ∃ c : TimeChart n E r R₀,
      (fun j => v j x) =ᶠ[𝓝 r] test c ∧ (fun j => F j x) =ᶠ[𝓝 r] c.log) :
    Moving ν μ v F I where
  toFamily := a
  velocity := cv
  variation := cf
  diff r hr x := by
    obtain ⟨c, hv, _⟩ := charts r hr x
    exact ((hd c).hasDerivAt.congr_of_eventuallyEq hv).differentiableAt
  diffLog r hr x := by
    obtain ⟨c, _, hf⟩ := charts r hr x
    exact (c.d_log.congr_of_eventuallyEq hf).differentiableAt

variable [CompactSpace X] [BorelSpace X] [IsFiniteMeasure ν]

theorem Window.of_family {V : ℝ} (a : Family ν μ v F (Ico s (s+T))) (hp : 0 ≤ p)
    (hV : ∀ t ∈ Ioo s (s+T), (μ t).real univ ≤ V)
    (hv : ∀ t ∈ Ioo s (s+T), ∀ x, 0 ≤ v t x) :
    Window μ v s T p V where
  volume := hV
  spatial _ ht := slice a.values (Ioo_subset_Ico_self ht)
  nonneg := hv
  time := a.continuous_moment p hp

/-- For either potential estimate, the remaining spatial test may use the
explicit rate instead of postulating the derivative of the integral. -/
theorem tested (a : Moving ν μ v F (Ico s (s+T))) (hp : 1 ≤ p) (ht : t ∈ Ioo s (s+T))
    {R : ℝ → Prop} (h : R (TimeIntegral.rate (μ t) p (v t) (speed v t) (speed F t))) :
    ∃ d, HasDerivAt (fun j => moment (μ j) p (v j)) d t ∧ R d :=
  ⟨_, a.moment_deriv hp (by rwa [interior_Ico]), h⟩

/-- (4.42) divided by p. The two signed spatial terms are integrals of
the heat operator and the volume source. -/
def Balance.of_green {m : Measure X} [IsFiniteMeasure m] {u du dF L D A B J : X → ℝ}
    (g : Spatial m u L D A B J) (hp : 1 < p) (hu : (∀ x, 0 < u x) ∨ 2 ≤ p)
    (cu : Continuous du) (cf : Continuous dF) :
    Balance p (∫ x, u x ^ (p-2) * A x ∂m) (∫ x, u x ^ p * B x ∂m)
      (TimeIntegral.rate m p u du dF) where
  J := ∫ x, u x ^ (p-1) * J x ∂m
  H := ∫ x, u x ^ (p-1) * (du x - L x) ∂m
  R := (∫ x, u x ^ p * (dF x - D x) ∂m)/p
  flux := g.flux hp hu
  equation := g.balance hp hu cu cf

/-- Test a pointwise upper bound for the heat operator with the signed
volume correction. This applies to both gradient_source and trace_source. -/
theorem Balance.tested {m : Measure X} [IsFiniteMeasure m] {u du dF L D A B J f : X → ℝ}
    (g : Spatial m u L D A B J) (hp : 1 < p) (hu : (∀ x, 0 < u x) ∨ 2 ≤ p)
    (cu : Continuous du) (cf : Continuous dF) (hf : Continuous f)
    (h : ∀ x, du x - L x + ((dF x - D x)/p)*u x ≤ f x) :
    let b := Balance.of_green g hp hu cu cf
    b.H + b.R ≤ ∫ x, u x ^ (p-1) * f x ∂m := by
  have hp₀ := zero_lt_one.trans hp
  have hp₁ := sub_nonneg.mpr hp.le
  have hi (r : ℝ) (hr : 0 ≤ r) {z : X → ℝ} (hz : Continuous z) :
      Integrable (fun x => u x ^ r * z x) m :=
    ((g.values.rpow_const (p := r) fun _ => .inr hr).mul hz).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have ia := hi _ hp₁ (cu.sub g.lap)
  have ib := (hi _ hp₀.le (cf.sub g.lapLog)).div_const p
  simp only [Pi.sub_apply] at ia ib
  change (∫ x, u x ^ (p-1) * (du x - L x) ∂m) +
    (∫ x, u x ^ p * (dF x - D x) ∂m)/p ≤ _
  rw [← integral_div, ← integral_add ia ib]
  refine integral_mono (ia.add ib) (hi _ hp₁ hf) (fun x => ?_)
  have he : u x ^ p = u x ^ (p-1) * u x := by
    rw [← Real.rpow_add_one' (g.nonneg x) (by linarith : p-1+1 ≠ 0), sub_add_cancel]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h x) (Real.rpow_nonneg (g.nonneg x) _))
  rw [he]
  exact le_of_eq (by ring)

theorem moment_balance {L D A B J : X → ℝ} (a : Moving ν μ v F I)
    (hp : 1 < p) (ht : t ∈ interior I) (hu : (∀ x, 0 < v t x) ∨ 2 ≤ p)
    (g : Spatial (μ t) (v t) L D A B J) :
    ∃ d, HasDerivAt (fun j => moment (μ j) p (v j)) d t ∧
      Nonempty (Balance p (∫ x, v t x ^ (p-2) * A x ∂μ t)
        (∫ x, v t x ^ p * B x ∂μ t) d) := by
  have : IsFiniteMeasure (μ t) :=
    finite_exp_density (slice a.logs (interior_subset ht)) (a.density t (interior_subset ht))
  exact ⟨_, a.moment_deriv hp.le ht, ⟨Balance.of_green g hp hu
    (slice a.velocity ht) (slice a.variation ht)⟩⟩

end Potential
variable [CompactSpace X] [BorelSpace X] [IsFiniteMeasure ν]

/-- Starting point for the gradient bound with no assumed derivative or
continuity of the integrated moment. -/
theorem Potential.GradientTests.of_moving {g : Potential.GradientData}
    {N : ℝ → ℝ} {n S r V : ℝ}
    (a : Moving ν μ v F (Ico s (s+T))) (hp : 1 ≤ p)
    (hV : ∀ t ∈ Ioo s (s+T), (μ t).real univ ≤ V)
    (hv : ∀ t ∈ Ioo s (s+T), ∀ x, 0 ≤ v t x)
    (compare : ∀ t ∈ Ioo s (s+T), N t ≤ g.factor * moment (μ t) p (v t))
    (test : ∀ t ∈ Ioo s (s+T), Nonempty (Potential.GradientBalance g n p S r
      (moment (μ t) p (v t)) (moment (μ t) (p+n⁻¹) (v t)) (moment (μ t) (p-1/2) (v t))
      (TimeIntegral.rate (μ t) p (v t) (speed v t) (speed F t)))) :
    Potential.GradientTests g μ N v n p S r V s T where
  window := .of_family a.toFamily (zero_le_one.trans hp) hV hv
  compare := compare
  test t ht := Potential.tested a hp ht (test t ht)

namespace Pressure
variable {b : Parameters} {a : ℝ → Slice X}

/-- Assemble the pressure energy test using the unnormalized (4.42).
Only the pointwise heat computation, geometry of the two Green formulas
and the remaining signed spatial contractions enter the slice test. -/
theorem flow_of_green {L D A J H W S : X → ℝ}
    (h : Moving ν (fun r => (a r).μ) (fun r => (a r).u b.δ) (fun r => (a r).F) I)
    (ht : t ∈ _root_.interior I)
    (g : Spatial (a t).μ ((a t).u b.δ) L D A (a t).g J)
    (ch : Continuous H) (cw : Continuous W) (cs : Continuous S)
    (curvature : ∀ x, speed (fun r => (a r).F) t x - D x ≤ b.curvature * (a t).R x)
    (pointwise : ∀ x, Bochner ((a t).F x) ((a t).g x) ((a t).R x) b.δ b.bochner
      (speed (fun r => (a r).u b.δ) t x - L x) (H x) (W x) (S x))
    (parts : (a t).Contractions b.p b.δ b.contraction
      (∫ x, (a t).dirichlet b.p b.δ A x ∂(a t).μ)
      ((a t).tested b.p b.δ H) ((a t).tested b.p b.δ W) (2*(a t).tested b.p b.δ S)) :
    ∃ d, HasDerivAt (fun j => (a j).energy b.p b.δ) d t ∧ Nonempty (FlowTest b (a t) d) := by
  have cu := slice h.velocity ht
  have cf := slice h.variation ht
  exact ⟨_, h.moment_deriv b.good.large.le ht, ⟨{
    z := fun x => speed (fun r => (a r).u b.δ) t x - L x
    H := H
    W := W
    S := S
    G := A
    v := J
    R := fun x => speed (fun r => (a r).F) t x - D x
    cz := cu.sub g.lap
    ch := ch
    cw := cw
    cs := cs
    cg := g.grad
    cv := g.pair
    cr := cf.sub g.lapLog
    dirichlet := g.energy
    gram := g.gram
    curvature := curvature
    pointwise := pointwise
    balance := (g.undivided b.large cu cf).le
    parts := parts
  }⟩⟩

end Pressure

/-- The small-F branch uses the same moving-volume derivative.
The spatial estimate is required only on small slices. -/
theorem SmallF.Evolution.of_moving {c : SmallF.Constants p} {σ : ℝ → SmallF.Slice X}
    (h : Moving ν (fun r => (σ r).μ) (fun r => (σ r).u c.K) (fun r => (σ r).F) (Ico 0 T))
    (elliptic : ∀ t ∈ Ioo 0 T, (∀ x, |(σ t).F x| ≤ 1) → SmallF.SliceBounds c (σ t))
    (test : ∀ t ∈ Ioo 0 T, (∀ x, |(σ t).F x| ≤ c.δ) →
      (σ t).Tested p c.K c.C c.δ (TimeIntegral.rate (σ t).μ p ((σ t).u c.K)
        (speed (fun r => (σ r).u c.K) t) (speed (fun r => (σ r).F) t))) :
    SmallF.Evolution c σ T where
  continuous := h.toFamily.continuous_moment p c.pos.le
  elliptic := elliptic
  tested t ht hf := ⟨_, h.moment_deriv c.hp.le (by rwa [interior_Ico]), test t ht hf⟩

end PCF.ContinuationEstimates
