module

public import Kahler.CoverGradient
public import Kahler.CoverRatio
public import Kahler.EvolvingGradient
import Mathlib.Tactic.NormNum

/-! # Joint regularity of moving potentials in fixed charts

The spatial derivatives are partial Fréchet derivatives of the joint
function. The choice of an auxiliary pointwise normal frame need not
vary regularly in space or in time.
-/
@[expose] public section
namespace Kahler
open Set MatrixCalculus ComplexCoordinates ComplexHessian
open PotentialChart (complexify smooth_complexify)
open scoped ComplexOrder Matrix.Norms.Operator

/-- Taking the spatial Wirtinger derivative spends one derivative in
the joint regularity. The parameter set need not be open. -/
theorem ComplexHessian.joint_dz {T E : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E} {I : Set T}
    {f : T → E → ℂ} {m : WithTop ℕ∞} (X Y : E) (ho : IsOpen U)
    (h : ContDiffOn ℝ (m+1) (Function.uncurry f) (I ×ˢ U)) :
    ContDiffOn ℝ m (Function.uncurry fun r => dz X Y (f r)) (I ×ˢ U) := by
  have d := h.fderiv_right ho
  exact ((d.clm_apply contDiffOn_const).sub
    (contDiffOn_const.mul (d.clm_apply contDiffOn_const))).div_const _

namespace ComplexCover.Potential

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} (b : a.Potential) (u : ℝ → a.Potential)
  {I : Set ℝ} (hI : IsOpen I)
  (hu : ∀ i, ContDiffOn ℝ 4 (fun z : ℝ × (ι → ℂ) => (u z.1).v i z.2)
    (I ×ˢ (a.e i).source))
include hI hu

theorem joint_metric (i : κ) :
    ContDiffOn ℝ 2 (fun z : ℝ × (ι → ℂ) => (u z.1).metric i z.2)
      (I ×ˢ (a.e i).source) := by
  intro z hz
  have h := (smooth_complexify (hu i)).contDiffAt
    ((hI.prod (a.e i).open_source).mem_nhds hz)
  exact (joint_gram X Y (u := fun t => (u t).localPotential i) (t := z.1)
    (x := z.2) h).contDiffWithinAt

/-- Both determinants stay in the slit plane by positivity. The sign
of the ratio is moving log determinant minus background log determinant. -/
theorem joint_ratio (i : κ) :
    ContDiffOn ℝ 2 (Function.uncurry fun t y => b.ratio (u t) (a.e i y))
      (I ×ˢ (a.e i).source) := by
  let g := fun z : ℝ × (ι → ℂ) => (u z.1).metric i z.2
  have h : ContDiffOn ℝ 2 (logDet g - logDet (b.metric i) ∘ Prod.snd)
      (I ×ˢ (a.e i).source) := by
    intro z hz
    have dg := (joint_metric u hI hu i).contDiffAt
      ((hI.prod (a.e i).open_source).mem_nhds hz)
    have dl := contDiff_logDet dg
      (Complex.mem_slitPlane_iff.mpr (.inl (Complex.pos_iff.mp ((u z.1).metric_det_pos hz.2)).1))
    exact (dl.sub ((b.smooth_logDet hz.2).comp z contDiffAt_snd)).contDiffWithinAt
  exact (Complex.reCLM.contDiff.comp_contDiffOn h).congr fun z hz =>
    b.ratio_eq (u z.1) hz.2

variable {f : ℝ → M → ℝ}
  (hf : ∀ i, ContDiffOn ℝ 2 (Function.uncurry fun t y => f t (a.e i y))
    (I ×ˢ (a.e i).source))
include hf

/-- Differentiate the covector tensor and the full inverse metric in
the same fixed chart. -/
theorem joint_chartNormSq (i : κ) :
    ContDiffOn ℝ 1 (Function.uncurry fun t => (u t).chartNormSq (f t) i)
      (I ×ˢ (a.e i).source) := by
  let v := fun t => complexify (f t ∘ a.e i)
  have dv : ContDiffOn ℝ (1+1) (Function.uncurry v) (I ×ˢ (a.e i).source) :=
    (smooth_complexify (hf i)).of_le (by norm_num)
  intro z hz
  have hn := (hI.prod (a.e i).open_source).mem_nhds hz
  have dg (j : ι) := (joint_dz (X j) (Y j) (a.e i).open_source dv).contDiffAt hn
  have dt : ContDiffAt ℝ 1 (fun p : ℝ × (ι → ℂ) =>
      MixedGradient.tensor (ScalarHessian.grad X Y (v p.1) p.2)) z :=
    contDiffAt_entries.mpr fun j k =>
      (dg j).mul (Complex.conjCLE.contDiff.contDiffAt.comp z (dg k))
  have di := contDiff_inv (((joint_metric u hI hu i).contDiffAt hn).of_le one_le_two)
    (isUnit_iff_ne_zero.mpr ((u z.1).metric_det_pos hz.2).ne')
  exact ((Matrix.traceLinearMap ι ℝ ℂ).toContinuousLinearMap.contDiff.contDiffAt.comp z
    (dt.mul di)).contDiffWithinAt

/-- Replacing the fixed chart formula by the real scalar evaluated in
any simultaneous normal frame leaves the same regularity. -/
theorem joint_frame_normSq (v : ℝ → a.Potential) (i : κ) :
    ContDiffOn ℝ 1 (Function.uncurry fun t y =>
      (((u t).frame (v t) (a.e i y)).normSq ((u t).pull (v t) (f t) (a.e i y)) 0).re)
      (I ×ˢ (a.e i).source) := by
  refine (Complex.reCLM.contDiff.comp_contDiffOn (joint_chartNormSq u hI hu hf i)).congr ?_
  intro z hz
  have hs (j : κ) : ContDiffOn ℝ 1 (f z.1 ∘ a.e j) (a.e j).source :=
    ((hf j).of_le one_le_two).comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun _ hy => ⟨hz.1,hy⟩)
  exact congrArg Complex.re ((u z.1).frame_normSq_chart (v z.1) hs hz.2)

end ComplexCover.Potential
end Kahler
