module

public import Kahler.Parabolic.FrozenForward
public import PCF.W1pEstimate.Evolution.CoverCentered
public import PCF.W1pEstimate.Evolution.PressureWindow

/-! # The background-normal time chart for the pressure criterion

In the chart chosen at t the potential at r is the actual chart
potential of the r-slice. The source in the local velocity includes
the spatial constant of the velocity equation at t. No control or
time differentiability of that constant is needed for these identities.
-/
@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.CoverPath
open Kahler Filter Set MeasureTheory Potential Static.Potential
open scoped Topology

variable {n : ℕ} {κ M : Type*} [MetricSpace M] {a : ComplexCover (Fin n) κ M}
  {b : a.Potential} (c : CoverPath b) {t m : ℝ} {I : Set ℝ}

/-- Forward trace test with its own weight parameter. -/
def forward (l r : ℝ) (x : M) :=
  Real.exp (Forward.H l (c.φ r x) (c.F r x)) * Wedge.trace (b.frame (c.u r) x).a

/-- The gradient is measured with the fixed background metric. -/
def gradient (B : GradientWeight) (r : ℝ) (x : M) :=
  let s := b.frame (c.u r) x
  Real.exp (B.H (c.φ r x) (c.F r x)) * ((s.normSq s.phi 0).re + 2)

theorem joint_phi (op : IsOpen I) (d : c.Joint I) (i : κ) :
    ContDiffOn ℝ 4 (Function.uncurry fun r y => c.φ r (a.e i y)) (I ×ˢ (a.e i).source) :=
  fun z hz => (c.joint_potential op d hz.1 i z.2 hz.2).contDiffWithinAt

theorem joint_forward (op : IsOpen I) (d : c.Joint I) (l : ℝ) (i : κ) :
    ContDiffOn ℝ 1 (Function.uncurry fun r y => c.forward l r (a.e i y))
      (I ×ˢ (a.e i).source) := by
  have dp := (c.joint_phi op d i).of_le (show (1 : WithTop ℕ∞) ≤ 4 by norm_num)
  have df := (b.joint_ratio c.u op d i).of_le one_le_two
  have ds := (b.joint_frame_S (p := c.u) op d i).of_le one_le_two
  exact (((contDiffOn_const (c := -l) |>.mul dp).add (dp.pow 2)).add (df.pow 2)).exp.mul ds

theorem joint_gradient (op : IsOpen I) (d : c.Joint I) (B : GradientWeight) (i : κ) :
    ContDiffOn ℝ 1 (Function.uncurry fun r y => c.gradient B r (a.e i y))
      (I ×ˢ (a.e i).source) := by
  have dp (j : κ) := (c.joint_phi op d j).of_le (show (2 : WithTop ℕ∞) ≤ 4 by norm_num)
  have db (j : κ) : ContDiffOn ℝ 4 (fun z : ℝ × (Fin n → ℂ) => b.v j z.2)
      (I ×ˢ (a.e j).source) :=
    (b.smooth j).comp contDiffOn_snd fun _ hz => hz.2
  have dg := ComplexCover.Potential.joint_frame_normSq (fun _ => b) op db dp c.u i
  have dh := (dp i).of_le one_le_two
  have df := (b.joint_ratio c.u op d i).of_le one_le_two
  have dw := (((contDiffOn_const (c := -B.lam) |>.mul dh).add (dh.pow 2)).add
    (contDiffOn_const (c := B.δ) |>.mul (df.pow 2))).exp
  refine (dw.mul (dg.add (contDiffOn_const (c := 2)))).congr ?_
  intro z _
  let r := z.1
  let x := a.e i z.2
  let s := b.frame (c.u r) x
  exact congrArg (fun v : ℂ => Real.exp (B.H (c.φ r x) (c.F r x)) * (v.re + 2))
    ((s.normSq_congr ((c.represents r).phi x)).eq_of_nhds)

namespace At
variable {c} (v : c.At t m) (op : IsOpen I) (d : c.Joint I) (ht : t ∈ I)

def forwardChart (x : M) : TimeChart n (Fin n → ℂ) t m where
  s := b.frame (c.u t) x
  u r := b.frozen (c.u t) (c.u r) x
  P y := b.pull (c.u t) (c.P t) x y + (v.offset : ℂ)
  at_u := rfl
  smooth := (b.joint_frozen (c.u t) (p := c.u) op d ht x).of_le (by norm_num)
  pressure := (b.smooth_pull (c.u t) (by norm_num : (2 : WithTop ℕ∞) ≤ 4)
    (fun i => (v.pressure i).of_le (by norm_num)) x).add contDiffAt_const
  flow := by
    filter_upwards [b.frame_F (c.u t) x, b.param_mem (c.u t) x] with y hf hy
    let z := (b.coordinates (c.u t) x).map y
    let p := b.param (c.u t) x y
    have eq : (fun r => b.frozen (c.u t) (c.u r) x y) =
        fun r => (b.v (a.index x) z : ℂ) + (c.φ r p : ℂ) := by
      funext r
      change ((c.u r).v (a.index x) z : ℂ) = _
      rw [← Complex.ofReal_add]
      exact congrArg Complex.ofReal (by
        rw [show c.φ r p = _ from (c.represents r _ _ hy).symm]
        exact (add_sub_cancel _ _).symm)
    rw [eq, hf]
    have h := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (v.flow p)).const_add
      (b.v (a.index x) z : ℂ)
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_add, add_assoc] at h
    exact h
  poisson := by
    unfold NormalPair.lap
    rw [ScalarHessian.lap_add_const]
    exact (b.frame_lap (c.u t) (fun i => (v.pressure i).of_le (by norm_num)) x).trans
      (v.poisson_background x)

theorem forward_agrees (x : M) :
    ((v.forwardChart op d ht x).P (v.forwardChart op d ht x).s.x).re =
      c.P t x - (-v.offset) := by
  change (b.pull (c.u t) (c.P t) x 0 + (v.offset : ℂ)).re = _
  rw [b.pull_center, Complex.add_re, Complex.ofReal_re, Complex.ofReal_re, sub_neg_eq_add]

theorem forward_phi_at (x : M) (r : ℝ) :
    let q := v.forwardChart op d ht x
    q.u r q.s.x - q.s.b q.s.x = (c.φ r x : ℂ) :=
  ((c.represents r).frozen_phi (c.u t) x).eq_of_nhds.trans (b.pull_center (c.u t) _ x)

theorem forward_log_at (x : M) (r : ℝ) :
    let q := v.forwardChart op d ht x
    q.s.logRatio q.u r q.s.x = (c.F r x : ℂ) :=
  (b.frozen_logRatio (c.u t) (c.u r) x).eq_of_nhds.trans (b.pull_center (c.u t) _ x)

theorem forward_log (x : M) :
    (fun r => c.F r x) =ᶠ[𝓝 t] (v.forwardChart op d ht x).log :=
  Eventually.of_forall fun r =>
    ((congrArg Complex.re (v.forward_log_at op d ht x r)).trans (Complex.ofReal_re _)).symm

theorem forward_grad (B : GradientWeight) (x : M) :
    (fun r => c.gradient B r x) =ᶠ[𝓝 t] (v.forwardChart op d ht x).curve.test B 2 := by
  refine Eventually.of_forall fun r => ?_
  let q := v.forwardChart op d ht x
  have hp : q.curve.φ r q.s.x = (c.φ r x : ℂ) := v.forward_phi_at op d ht x r
  have hf : q.curve.F r q.s.x = (c.F r x : ℂ) := v.forward_log_at op d ht x r
  have hg : q.curve.gradient r =
      ((b.frame (c.u r) x).normSq (b.frame (c.u r) x).phi 0).re :=
    congrArg Complex.re ((c.represents r).frozen_gradient (c.u t) x)
  change c.gradient B r x = q.curve.test B 2 r
  rw [GradientCurve.test, GradientCurve.exponent, hp, hf, hg, Complex.ofReal_re,
    Complex.ofReal_re]
  rfl

theorem forward_lap (l : ℝ) (x : M) :
    (fun r => c.forward l r x) =ᶠ[𝓝 t]
      Forward.test (v.forwardChart op d ht x).s l (v.forwardChart op d ht x).u := by
  refine Eventually.of_forall fun r => ?_
  let q := v.forwardChart op d ht x
  have hs : q.s.complexLap (q.u r) q.s.x = (Wedge.trace (b.frame (c.u r) x).a : ℂ) :=
    (b.frozen_forward (c.u t) (c.u r) x).eq_of_nhds.trans (b.pull_center (c.u t) _ x)
  change c.forward l r x = Forward.test q.s l q.u r
  rw [Forward.test, Forward.weight, NormalPair.forwardAt, v.forward_phi_at op d ht x r,
    v.forward_log_at op d ht x r, hs, Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_re]
  rfl

end At

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [Fintype κ]
  (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]
  {g : Pressure.Geometry n} {s L : ℝ} {w : ℝ → ℝ}

/-- All three tests use a common time window. Its left endpoint only
needs to lie in the open interval of joint regularity. -/
theorem forwardWindow (op : IsOpen I) (d : c.Joint I) (o : g.Order)
    (σ : SmoothingScale w o.parameters.allowance) (sub : Ico s (s+L) ⊆ I) :
    Pressure.Geometry.Order.RegularWindow o (b.volume ν) (c.pressureSlice ν)
      (c.forward (o.lam σ)) (c.gradient g.b) s L := by
  have hm := c.moving ν op d o.δ
  have hv := a.time_regular (φ := c.gradient g.b) (I := I) (by
    rw [op.interior_eq]
    exact c.joint_gradient op d g.b)
  have hu := a.time_regular (φ := c.forward (o.lam σ)) (I := I) (by
    rw [op.interior_eq]
    exact c.joint_forward op d (o.lam σ))
  have hi : Ico s (s+L) ×ˢ (univ : Set M) ⊆ I ×ˢ univ :=
    prod_mono sub Subset.rfl
  have hj : Ioo s (s+L) ×ˢ (univ : Set M) ⊆ interior I ×ˢ univ :=
    prod_mono (by rw [op.interior_eq]; exact Ioo_subset_Ico_self.trans sub) Subset.rfl
  refine ⟨⟨fun r hr => hm.density r (sub hr), hm.values.mono hi, hm.logs.mono hi⟩,
    ?_, ?_, hv.2.1.mono hj, hu.2.1.mono hj, hm.variation.mono hj, hm.velocity.mono hj⟩
  · rw [op.interior_eq] at hv
    exact hv.1.mono hi
  · rw [op.interior_eq] at hu
    exact hu.1.mono hi

end PCF.ContinuationEstimates.CoverPath
