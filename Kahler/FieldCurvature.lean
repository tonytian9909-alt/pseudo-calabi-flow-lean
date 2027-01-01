module

public import Kahler.FieldPullback
public import Kahler.Energy.FutakiVariation
import Mathlib.Tactic.NormNum

/-! # Differentiating scalar curvature and the volume ratio in a holomorphic direction

The only compatibility condition on a real global velocity `θ` is the
equality of its complex Hessian with the metric variation in a chart.
The two covariance formulas do not depend on an additive gauge.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open Matrix Set Filter ComplexCoordinates ComplexHessian MatrixCalculus
open PotentialChart (complexify)
open scoped Topology Matrix.Norms.Operator ComplexOrder ContDiff

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} {b k : a.Potential} {i : κ} {z : ι → ℂ}
  {Z : (ι → ℂ) → (ι → ℂ)} {θ u : a.Test4}

/-- The potential of the infinitesimal pullback, modulo pluriharmonic terms. -/
def FieldVelocity (b : a.Potential) (i : κ) (Z : (ι → ℂ) → (ι → ℂ)) (θ : a.Test4) :=
  ∀ y ∈ (a.e i).source, gram X Y (fun p => fderiv ℝ (b.localPotential i) p (Z p)) y =
    a.hessian θ.val i y

theorem FieldVelocity.metric_deriv (vel : b.FieldVelocity i Z θ) (hb : b.Smooth)
    (hz : z ∈ (a.e i).source) (hZ : ContDiffAt ℂ 5 Z z) :
    HasDerivAt (fun t => b.fieldMetric i Z t z) (a.hessian θ.val i z) 0 := by
  rw [← vel z hz]
  exact gram_fieldStep_deriv hZ (hb.localPotential_five hz)

theorem FieldVelocity.log_deriv (vel : b.FieldVelocity i Z θ) (hb : b.Smooth)
    (hz : z ∈ (a.e i).source) (hZ : ContDiffAt ℂ 5 Z z) :
    HasDerivAt (fun t => logDet (b.fieldMetric i Z t) z)
      (b.laplacian θ.val (a.e i z) : ℂ) 0 := by
  have slit := b.fieldMetric_det (Z := Z) hz
  have d := (det_hasDerivAt (vel.metric_deriv hb hz hZ)
    (isUnit_iff_ne_zero.mpr (Complex.slitPlane_ne_zero slit))).clog_real slit
  rw [mul_div_cancel_left₀ _ (Complex.slitPlane_ne_zero slit), fieldMetric_zero] at d
  rw [← b.chartLap_eq (Test4.twice θ) hz]
  exact d

theorem FieldVelocity.ricci_deriv (vel : b.FieldVelocity i Z θ) (hb : b.Smooth)
    (hz : z ∈ (a.e i).source) (hZ : ContDiffAt ℂ 5 Z z) :
    HasDerivAt (fun t => -gram X Y (logDet (b.fieldMetric i Z t)) z)
      (-a.hessian (b.laplacian θ.val) i z) 0 := by
  have c : ContDiffAt ℝ 3 (Function.uncurry fun t => logDet (b.fieldMetric i Z t)) (0,z) :=
    contDiff_logDet (fieldMetric_joint hb hz hZ) (b.fieldMetric_det hz)
  refine (hasDerivAt_gram X Y c (v := complexify (b.laplacian θ.val ∘ a.e i)) ?_).neg
  filter_upwards [(a.e i).open_source.mem_nhds hz, hZ.eventually (by simp)] with y hy dy
  exact vel.log_deriv hb hy dy

theorem Smooth.twice_scalarCurvature (hb : b.Smooth) : a.Twice b.scalarCurvature := by
  intro i
  have reg (j : κ) : ContDiffOn ℝ 6 (fun p : ℝ × (ι → ℂ) => b.v j p.2)
      (univ ×ˢ (a.e j).source) :=
    ((hb j).of_le (show (6 : WithTop ℕ∞) ≤ ∞ by simp)).comp
      (contDiffOn_snd (s := (univ : Set ℝ) ×ˢ (a.e j).source)) (fun _ hy => hy.2)
  have slice : ContDiffOn ℝ 2 (fun y : ι → ℂ => ((0 : ℝ),y)) (a.e i).source :=
    contDiffOn_const.prodMk contDiffOn_id
  have r := (joint_scalarCurvature (g := fun _ => b) isOpen_univ reg i).comp slice
    (fun _ hy => ⟨mem_univ _, hy⟩)
  simpa only [Function.comp_def] using r

theorem FieldVelocity.scalar {x : M} (vel : b.FieldVelocity (a.index x) Z θ)
    (hb : b.Smooth) (hZ : ContDiffAt ℂ 5 Z (a.point x)) :
    b.scalarVariation θ x =
      fderiv ℝ (b.scalarCurvature ∘ a.e (a.index x)) (a.point x) (Z (a.point x)) := by
  have hz := a.point_mem x
  have d := relativeReal_deriv (vel.metric_deriv hb hz hZ) (vel.ricci_deriv hb hz hZ)
    (isUnit_iff_ne_zero.mpr (Complex.slitPlane_ne_zero (b.fieldMetric_det hz)))
  rw [fieldMetric_zero, relativePair_comm, relativeReal, Matrix.mul_neg, Matrix.trace_neg,
    Complex.neg_re] at d
  have c := ((hb.twice_scalarCurvature (a.index x)).contDiffAt
    ((a.e _).open_source.mem_nhds hz)).of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)
  exact d.unique ((fieldStep_direction (Z := Z) c).congr_of_eventuallyEq
    (fieldMetric_scalar hb hz hZ))

theorem FieldVelocity.real_log_deriv (vel : b.FieldVelocity i Z θ) (hb : b.Smooth)
    (hz : z ∈ (a.e i).source) (hZ : ContDiffAt ℂ 5 Z z) :
    HasDerivAt (fun t => (logDet (b.fieldMetric i Z t) z).re)
      (b.laplacian θ.val (a.e i z)) 0 := by
  have d := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (vel.log_deriv hb hz hZ)
  exact d

theorem FieldVelocity.volume_ratio (vb : b.FieldVelocity i Z θ)
    (vk : k.FieldVelocity i Z u) (hb : b.Smooth) (hk : k.Smooth)
    (hz : z ∈ (a.e i).source) (hZ : ContDiffAt ℂ 5 Z z) :
    b.laplacian θ.val (a.e i z) = k.laplacian u.val (a.e i z) +
      fderiv ℝ (k.ratio b ∘ a.e i) z (Z z) := by
  have d := (vb.real_log_deriv hb hz hZ).sub (vk.real_log_deriv hk hz hZ)
  have c := ((k.smooth_ratio b i).contDiffAt
    ((a.e _).open_source.mem_nhds hz)).of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)
  rw [add_comm, ← sub_eq_iff_eq_add]
  refine d.unique ((fieldStep_direction (Z := Z) c).congr_of_eventuallyEq ?_)
  filter_upwards [fieldStep_mem hz Z, fieldMetric_ne hb hz hZ, fieldMetric_ne hk hz hZ]
    with t ht dn dk
  rw [Pi.sub_apply, Function.comp_apply, k.ratio_eq b ht, ← Complex.sub_re]
  exact congrArg Complex.re (logDet_sub_congruence (b.fieldMetric_eq hZ ht)
    (k.fieldMetric_eq hZ ht) dn dk)

end Kahler.ComplexCover.Potential
