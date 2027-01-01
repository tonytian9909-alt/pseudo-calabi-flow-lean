module

public import Kahler.CoverLift
public import Kahler.TimeCover
public import Kahler.JointCover
public import PCF.W1pEstimate.Evolution.CoverDensity
public import PCF.W1pEstimate.Evolution.CenteredChart

/-! # Velocity and moving moments in a fixed complex atlas

The pressure and potentials can be extended by arbitrary spatially
regular slices outside the time interval. The equations and all joint
regularity below are only tested at interior times.
-/
@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates
open Kahler MeasureTheory Filter Set
open scoped Topology ComplexOrder

variable {n : ℕ} {κ M : Type*} [MetricSpace M] {a : ComplexCover (Fin n) κ M}
  {b : a.Potential}

structure CoverPath (b : a.Potential) where
  u : ℝ → a.Potential
  φ : ℝ → M → ℝ
  P : ℝ → M → ℝ
  represents : ∀ r, b.Represents (u r) (φ r)
  pressure : ∀ r i, ContDiffOn ℝ 1 (P r ∘ a.e i) (a.e i).source

namespace CoverPath
variable (c : CoverPath b) {t m C : ℝ} {I : Set ℝ}

def F (r : ℝ) := b.ratio (c.u r)

def Joint (I : Set ℝ) : Prop :=
  ∀ i, ContDiffOn ℝ 4 (fun z : ℝ × (Fin n → ℂ) => (c.u z.1).v i z.2)
    (I ×ˢ (a.e i).source)

theorem joint_potential (op : IsOpen I) (d : c.Joint I) (ht : t ∈ I)
    (i : κ) (y : Fin n → ℂ) (hy : y ∈ (a.e i).source) :
    ContDiffAt ℝ 4 (Function.uncurry fun r z => c.φ r (a.e i z)) (t,y) := by
  have h := (d i).contDiffAt ((op.prod (a.e i).open_source).mem_nhds (show
    (t,y) ∈ I ×ˢ (a.e i).source from ⟨ht, hy⟩))
  have hb := (b.smooth i).contDiffAt ((a.e i).open_source.mem_nhds hy)
  refine (h.sub (hb.comp (t,y) contDiffAt_snd)).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_snd.eventually ((a.e i).open_source.mem_nhds hy)] with z hz
  exact (c.represents z.1 i z.2 hz).symm

/-- At an interior time the equation controls three spatial derivatives of
the sum, independently of the space-constant choice of normalization. -/
theorem regular_sum (op : IsOpen I) (d : c.Joint I) (ht : t ∈ I) {offset : ℝ}
    (flow : ∀ x, HasDerivAt (fun r => c.φ r x) (c.F t x + c.P t x + offset) t)
    (i : κ) : ContDiffOn ℝ 3 (fun z => c.F t (a.e i z) + c.P t (a.e i z)) (a.e i).source := by
  refine (a.e i).open_source.contDiffOn_iff.mpr fun y hy => ?_
  have dh : ContDiffAt ℝ 3 (fun z => c.F t (a.e i z) + c.P t (a.e i z) + offset) y :=
    contDiffAt_velocity (f := fun r z => c.φ r (a.e i z))
      (c.joint_potential op d ht i y hy) (by norm_num)
      (Eventually.of_forall fun z => flow (a.e i z))
  simpa only [add_sub_cancel_right] using dh.sub (contDiffAt_const (c := offset))

/-- Smooth density slices give the third derivative of the pressure along a
solution. This does not assume the Poisson solution operator gains derivatives. -/
theorem regular_pressure (op : IsOpen I) (d : c.Joint I) (ht : t ∈ I) {offset : ℝ}
    (flow : ∀ x, HasDerivAt (fun r => c.φ r x) (c.F t x + c.P t x + offset) t)
    (i : κ) (hf : ContDiffOn ℝ 3 (c.F t ∘ a.e i) (a.e i).source) :
    ContDiffOn ℝ 3 (c.P t ∘ a.e i) (a.e i).source := by
  simpa only [Function.comp_def, add_sub_cancel_left] using
    (c.regular_sum op d ht flow i).sub hf

/-- The velocity normalization is a single number at t. The Poisson
equation uses the trace of the background Ricci form in the moving metric. -/
structure At (t m : ℝ) where
  offset : ℝ
  flow : ∀ x, HasDerivAt (fun r => c.φ r x) (c.F t x + c.P t x + offset) t
  pressure : ∀ i, ContDiffOn ℝ 3 (c.P t ∘ a.e i) (a.e i).source
  poisson : ∀ x, let s := (c.u t).frame b x
    (c.u t).laplacian (c.P t) x = m - (s.ricci s.g).trace.re

variable {c} in
/-- Recover the extra spatial derivative of F from the equation. No
fifth derivative of the metric potentials is needed for this step. -/
theorem At.regular (v : c.At t m) (op : IsOpen I) (d : c.Joint I) (ht : t ∈ I)
    (i : κ) : ContDiffOn ℝ 3 (c.F t ∘ a.e i) (a.e i).source := by
  simpa only [Function.comp_def, add_sub_cancel_right] using
    (c.regular_sum op d ht v.flow i).sub (v.pressure i)

/-- The two inequalities only concern the background Ricci form. -/
def Ricci (t C : ℝ) : Prop :=
  ∀ x, let s := (c.u t).frame b x
    (s.ricci s.g + (C:ℂ) • s.g 0).PosSemidef ∧
    ((C:ℂ) • s.g 0 - s.ricci s.g).PosSemidef

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [Fintype κ]
  (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]

def slice (t : ℝ) := SmallF.coverSlice b (c.u t) ν (c.pressure t)

def pressureSlice (t : ℝ) := (c.slice ν t).pressureSlice

theorem joint_weight (op : IsOpen I) (d : c.Joint I) (K : ℝ) (i : κ) :
    ContDiffOn ℝ 1 (Function.uncurry fun r y => (c.slice ν r).u K (a.e i y))
      (I ×ˢ (a.e i).source) := by
  have df := b.joint_ratio c.u op d
  have dg := ComplexCover.Potential.joint_frame_normSq c.u op d df (fun _ => b) i
  have dw := (contDiffOn_const (c := K) |>.mul (((df i).of_le one_le_two).pow 2)).exp
  refine (dw.mul dg).congr ?_
  intro z _
  let t := z.1
  let x := a.e i z.2
  change Real.exp (K * (b.ratio (c.u t) x)^2) * Static.Trace.gradientAt (b.frame (c.u t) x)^2 =
    Real.exp (K * (b.ratio (c.u t) x)^2) *
      (((c.u t).frame b x).normSq ((c.u t).pull b (b.ratio (c.u t)) x) 0).re
  rw [Static.Trace.gradientAt_sq,
    (((c.u t).frame b x).normSq_congr (b.reverse_germ (c.u t) x)).eq_of_nhds]

theorem moving (op : IsOpen I) (d : c.Joint I) (K : ℝ) :
    TimeIntegral.Moving (b.volume ν) (fun r => (c.slice ν r).μ)
      (fun r => (c.slice ν r).u K) c.F I := by
  have dw := c.joint_weight ν op d K
  have df (i : κ) := (b.joint_ratio c.u op d i).of_le one_le_two
  refine TimeIntegral.Moving.of_cover a ?_ ?_ ?_
  · exact ⟨fun r _ => b.volume_ratio ν (c.u r),
      a.time_continuousOn (fun i => (dw i).continuousOn),
      a.time_continuousOn (fun i => (df i).continuousOn)⟩
  · rw [op.interior_eq]
    exact dw
  · rw [op.interior_eq]
    exact df

namespace At
variable {c} (v : c.At t m) (op : IsOpen I) (d : c.Joint I) (ht : t ∈ I)

def chart (x : M) : Pressure.DensityChart (Fin n) (Fin n → ℂ) t m :=
  Pressure.DensityChart.of_velocity ((c.u t).frame b x) ((c.u t).param b x)
    v.flow (b.reverse_germ (c.u t) x) ((c.u t).param_joint b le_rfl (c.joint_potential op d ht) x)
    ((c.u t).smooth_pull b (by norm_num) (v.regular op d ht) x)
    ((c.u t).smooth_pull b (by norm_num) v.pressure x)
    (((c.u t).frame_normalLap b (fun i => (v.pressure i).of_le (by norm_num)) x).trans
      (v.poisson x))

/-- In particular, the equalities required on a time neighbourhood hold
without taking a time derivative of the map choosing the normal frame. -/
theorem represents (x : M) : (v.chart op d ht x).Represents (c.pressureSlice ν) x := by
  refine ⟨Eventually.of_forall fun r => ?_, Eventually.of_forall fun r => ?_, ?_⟩
  · have e := (ComplexCover.Potential.lift_log c.represents t v.offset x r).eq_of_nhds
    rw [(c.u t).pull_center b (b.ratio (c.u r)) x] at e
    exact ((congrArg Complex.re e).trans (Complex.ofReal_re _)).symm
  · exact (Static.Trace.gradientAt_sq b (c.u r) x).trans
      (ComplexCover.Potential.lift_norm c.represents t v.offset x r).symm
  · exact congrArg (1 + ·) (b.frame_T_swap (c.u t) x)

def onSlice (w : a.Partition) (K : ℝ) (hc : 0 ≤ C) (hr : c.Ricci t C) :
    Pressure.DensityChart.OnSlice κ (Fin n → ℂ) (c.pressureSlice ν) K C
      (v.chart op d ht) ν where
  atlas := Static.Pressure.Atlas.of_cover (c.represents t) w ν
  localMap := (c.u t).param b
  cutoffs := Static.Pressure.Atlas.of_cover_cutoffs (c.represents t) w ν
  tests := Pressure.DensityFrame.Tests.of_cover v.pressure (v.regular op d ht) (c.represents t) w ν K
  represents := v.represents ν op d ht
  pressure := (SmallF.coverSlice_represents b (c.u t) ν (c.pressure t)).pressure
  realP _ := Eventually.of_forall fun _ => Complex.conj_ofReal _
  ricci x := ⟨hc, (hr x).1, (hr x).2⟩

end At
end CoverPath
end PCF.ContinuationEstimates
