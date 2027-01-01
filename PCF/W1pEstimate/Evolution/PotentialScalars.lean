module

public import PCF.W1pEstimate.Evolution.PotentialWindow
public import PCF.W1pEstimate.Static.PotentialGreen

/-! # Scalar representatives for the two potential estimates

Six scalar changes of coordinates suffice. The charts used to differentiate
the velocities need not be chosen continuously in time or space.
-/
@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.Pressure.Geometry.Order
open Kahler MeasureTheory Measure Potential Static.Potential ChartGreen
open scoped ComplexConjugate Topology

variable {n : ℕ} {g : Geometry n} {w : ℝ → ℝ} {κ X E V : Type*} [Fintype κ]
  [MetricSpace X] [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
  {t : ℝ} {ν : Measure V} {μ : Measure X} {o : g.Order}
  {σ : SmoothingScale w o.parameters.allowance} {u v : X → ℝ}
  {q : X → TimeChart n E t g.R₀} {z : X → E → ℂ}
  {a : PotentialAtlas κ μ ν (fun x => (q x).s)} {r : X → E → X}

structure Scalars (o : g.Order) (σ : SmoothingScale w o.parameters.allowance)
    (q : X → TimeChart n E t g.R₀) (a : PotentialAtlas κ μ ν (fun x => (q x).s))
    (u v : X → ℝ) (z : X → E → ℂ) : Prop where
  phi : a.Scalar (Forward.Fields.φ q) (fun x => (q x).s.phi)
  log : a.Scalar (Forward.Fields.F q) (fun x => (q x).s.F)
  pressure : a.Scalar (val (fun x => (q x).s) (fun x => (q x).P)) (fun x => (q x).P)
  approx : a.Scalar (val (fun x => (q x).s) z) z
  trace : a.Scalar u (Forward.Fields.U q (o.lam σ))
  grad : a.Scalar v (fun x => g.b.test (q x).s 2)
  realP : ∀ x, ∀ᶠ y in 𝓝 (q x).s.x, conj ((q x).P y) = (q x).P y
  realZ : ∀ x, ∀ᶠ y in 𝓝 (q x).s.x, conj (z x y) = z x y
  diffZ : ∀ x, DifferentiableAt ℝ (z x) (q x).s.x

namespace Scalars
variable (h : Scalars o σ q a u v z) (cut : a.Cutoffs r)

private theorem dPhi (c : TimeChart n E t g.R₀) :
    DifferentiableAt ℝ c.s.phi c.s.x := c.s.smooth_phi.differentiableAt (by norm_num)

private theorem rPhi (c : TimeChart n E t g.R₀) :
    ∀ᶠ y in 𝓝 c.s.x, conj (c.s.phi y) = c.s.phi y :=
  Filter.Eventually.of_forall fun y => by
    rw [NormalPair.phi, map_sub, c.s.real, c.s.baseReal]

private theorem dF (c : TimeChart n E t g.R₀) :
    DifferentiableAt ℝ c.s.F c.s.x := c.s.smooth_F.differentiableAt (by norm_num)

private theorem dP (c : TimeChart n E t g.R₀) :
    DifferentiableAt ℝ c.P c.s.x := c.pressure.differentiableAt (by norm_num)

private theorem dU (c : TimeChart n E t g.R₀) (l : ℝ) :
    DifferentiableAt ℝ (c.s.forwardTest (Forward.exponent c.s l)) c.s.x :=
  ((Forward.smooth_exponent c.s l).cexp.mul c.s.smooth_S).differentiableAt (by norm_num)

private theorem rU (c : TimeChart n E t g.R₀) (l : ℝ) :
    ∀ᶠ y in 𝓝 c.s.x, conj (c.s.forwardTest (Forward.exponent c.s l) y) =
      c.s.forwardTest (Forward.exponent c.s l) y := by
  filter_upwards [Forward.real_exponent c.s l, c.s.real_S] with y he hs
  rw [NormalPair.forwardTest, map_mul, ← Complex.exp_conj, he, hs]

include h cut

theorem forward_regular : Forward.Regular q (o.lam σ) z := by
  have p := h.phi.realTest h.phi (fun x => dPhi (q x)) (fun x => rPhi (q x))
  have pt := h.pressure.realTest h.trace (fun x => dP (q x)) h.realP
  have pf := h.pressure.realTest h.log (fun x => dP (q x)) h.realP
  have pp := h.pressure.realTest h.phi (fun x => dP (q x)) h.realP
  have ap := h.approx.realTest h.pressure h.diffZ h.realZ
  have l := h.log.realTest h.trace (fun x => dF (q x)) (fun x => (q x).s.real_F)
  have tr := h.trace.realTest h.trace (fun x => dU (q x) (o.lam σ))
    (fun x => rU (q x) (o.lam σ))
  obtain ⟨cl, cg⟩ := tr.continuousMoving cut
  obtain ⟨cf, cj⟩ := l.continuousMoving cut
  obtain ⟨cb, cu⟩ := pt.continuousBackground cut
  have cφ := (p.continuousBackground cut).2.congr fun x =>
    (q x).s.normalPairing_self (q x).s.phi
  exact ⟨h.phi.continuous cut, h.log.continuous cut, PotentialAtlas.Scalar.forward_trace cut,
    PotentialAtlas.Scalar.inverse_trace cut, cφ.sqrt, cl, cf, cg, (l.self.continuousMoving cut).2,
    cj, (pt.self.continuousMoving cut).2, cb, cu, (pp.continuousBackground cut).2,
    (pf.continuousBackground cut).2, (h.pressure.continuous cut).sub (h.approx.continuous cut),
    (ap.continuousMoving cut).2, (pt.continuousMoving cut).2⟩

theorem gradient_regular :
    Gradient.Regular (k := o.config) (⟨q, z⟩ : Gradient.Fields o.config X E t) := by
  have p := h.phi.realTest h.phi (fun x => dPhi (q x)) (fun x => rPhi (q x))
  have pf := h.phi.realTest h.log (fun x => dPhi (q x)) (fun x => rPhi (q x))
  have pu := h.phi.realTest h.grad (fun x => dPhi (q x)) (fun x => rPhi (q x))
  have pp := h.phi.realTest h.pressure (fun x => dPhi (q x)) (fun x => rPhi (q x))
  have pa := h.phi.realTest h.approx (fun x => dPhi (q x)) (fun x => rPhi (q x))
  have ap := h.approx.realTest h.phi h.diffZ h.realZ
  have l := h.log.realTest h.grad (fun x => dF (q x)) (fun x => (q x).s.real_F)
  have gv := h.grad.realTest h.grad
    (fun x => (g.b.smooth_test (q x).s 2).differentiableAt (by norm_num))
    (fun x => g.b.real_test (q x).s 2)
  obtain ⟨cl, cg⟩ := gv.continuousMoving cut
  obtain ⟨cf, cj⟩ := l.continuousMoving cut
  have cφ := h.phi.continuous cut
  have cF := h.log.continuous cut
  have cw : Continuous fun x => Real.exp (g.b.H (Forward.Fields.φ q x) (Forward.Fields.F q x)) :=
    (((continuous_const.mul cφ).add (cφ.pow 2)).add
      (continuous_const.mul (cF.pow 2))).rexp
  have cA : Continuous fun x => 2*Forward.Fields.φ q x - g.b.lam :=
    (continuous_const.mul cφ).sub continuous_const
  have cB : Continuous fun x => 1+2*g.b.δ*Forward.Fields.F q x :=
    continuous_const.add (continuous_const.mul cF)
  have cX := (p.continuousMoving cut).2
  have cY := (l.self.continuousMoving cut).2
  refine ⟨cw, PotentialAtlas.Scalar.forward_trace cut, cl, cf, cg, cY, cj, cX, ?_,
    (pu.continuousBackground cut).2, ?_,
    (h.pressure.continuous cut).sub (h.approx.continuous cut),
    cw.mul (ap.continuousBackground cut).2, ?_⟩
  · exact ((((cA.pow 2).mul cX).add ((cB.pow 2).mul cY)).add
      (((continuous_const.mul cA).mul cB).mul (pf.continuousMoving cut).2)).congr
        fun x => (g.b.moving_drift (q x).s).symm
  · exact ((cA.mul (p.continuousBackground cut).2).add
      (cB.mul (pf.continuousBackground cut).2)).congr
        fun x => (g.b.background_drift (q x).s).symm
  · exact cw.mul (((pp.continuousBackground cut).2.sub (pa.continuousBackground cut).2).congr
      fun x => (residual_pair (q x).s (dP (q x)) (h.diffZ x)).symm)

variable [BorelSpace X] [CompactSpace X] [IsFiniteMeasure μ] [BorelSpace V]
  [FiniteDimensional ℝ V] [IsAddHaarMeasure ν]

theorem forward_fluxes : Forward.Fluxes μ u q (o.lam σ) z := by
  have tr := h.trace.realTest h.trace (fun x => dU (q x) (o.lam σ))
    (fun x => rU (q x) (o.lam σ))
  have l := h.log.realTest h.trace (fun x => dF (q x)) (fun x => (q x).s.real_F)
  have pt := h.pressure.realTest h.trace (fun x => dP (q x)) h.realP
  exact ⟨tr.green cut, l.green cut, splitGreen cut (o.lam σ) pt
    (h.pressure.realTest h.phi (fun x => dP (q x)) h.realP)
    (h.pressure.realTest h.log (fun x => dP (q x)) h.realP),
    pressureGreen cut pt (h.pressure.realTest h.approx (fun x => dP (q x)) h.realP)⟩

theorem gradient_fluxes :
    let f : Gradient.Fields o.config X E t := ⟨q, z⟩
    Green μ v f.L f.A ∧ Green μ v f.D f.J ∧
    Green μ v (fun x => f.residual x + f.W x*f.e x*(f.T x-n) + f.W x*f.e x*f.drift x)
      (fun x => f.W x*f.e x*f.du x) := by
  have gv := h.grad.realTest h.grad
    (fun x => (g.b.smooth_test (q x).s 2).differentiableAt (by norm_num))
    (fun x => g.b.real_test (q x).s 2)
  have l := h.log.realTest h.grad (fun x => dF (q x)) (fun x => (q x).s.real_F)
  have pu := h.phi.realTest h.grad (fun x => dPhi (q x)) (fun x => rPhi (q x))
  have pf := h.phi.realTest h.log (fun x => dPhi (q x)) (fun x => rPhi (q x))
  have pp := h.phi.realTest h.pressure (fun x => dPhi (q x)) (fun x => rPhi (q x))
  have pa := h.phi.realTest h.approx (fun x => dPhi (q x)) (fun x => rPhi (q x))
  exact ⟨gv.green cut, l.green cut,
    gradientGreen cut g.b pu pf pp pa (fun x => dP (q x)) h.diffZ⟩

end Scalars
end PCF.ContinuationEstimates.Pressure.Geometry.Order
