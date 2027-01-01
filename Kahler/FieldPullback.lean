module

public import Kahler.HolomorphicVariation
public import Kahler.ScalarSymmetry
import Mathlib.Tactic.NormNum

/-! # Infinitesimal covariance of the Kähler scalar curvature

The pullback by `z ↦ z + t Z(z)` is needed only as a germ at `(0,z)`. Its
metric has velocity `∂∂̄(dV(Z))`, where `V` is the local Kähler potential.
We compute the scalar derivative using this velocity and also by
covariance. No local flow, global automorphism or completeness of `Z` is required.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open Matrix Set Filter ComplexCoordinates ComplexHessian MatrixCalculus
open PotentialChart (complexify smooth_complexify)
open scoped Topology Matrix.Norms.Operator ComplexOrder ContDiff

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} {b : a.Potential} {i : κ} {z : ι → ℂ}
  {Z : (ι → ℂ) → (ι → ℂ)}

def fieldMetric (b : a.Potential) (i : κ) (Z : (ι → ℂ) → (ι → ℂ)) (t : ℝ) :=
  gram X Y (b.localPotential i ∘ fieldStep Z t)

@[simp] theorem fieldMetric_zero : b.fieldMetric i Z 0 = b.metric i := by
  rw [fieldMetric, fieldStep_zero]
  rfl

theorem Smooth.localPotential_five (hb : b.Smooth) (hz : z ∈ (a.e i).source) :
    ContDiffAt ℝ 5 (b.localPotential i) z :=
  ((smooth_complexify (hb i)).contDiffAt ((a.e i).open_source.mem_nhds hz)).of_le (by simp)

theorem fieldMetric_joint (hb : b.Smooth) (hz : z ∈ (a.e i).source)
    (hZ : ContDiffAt ℂ 5 Z z) :
    ContDiffAt ℝ 3 (Function.uncurry (b.fieldMetric i Z)) (0,z) :=
  joint_gram_order X Y (m := 3)
    ((fieldStep_joint hZ (hb.localPotential_five hz)).of_le (by norm_num))

theorem fieldMetric_det (b : a.Potential) (hz : z ∈ (a.e i).source) :
    (b.fieldMetric i Z 0 z).det ∈ Complex.slitPlane := by
  rw [fieldMetric_zero]
  exact Complex.mem_slitPlane_iff.mpr (.inl (Complex.pos_iff.mp (b.metric_det_pos hz)).1)

theorem fieldMetric_ne (hb : b.Smooth) (hz : z ∈ (a.e i).source)
    (hZ : ContDiffAt ℂ 5 Z z) :
    ∀ᶠ t in 𝓝 (0 : ℝ), (b.fieldMetric i Z t z).det ≠ 0 := by
  have c : ContDiffAt ℝ 3 (fun t => b.fieldMetric i Z t z) 0 :=
    (fieldMetric_joint hb hz hZ).comp 0 (f := fun t => (t,z))
      (contDiffAt_id.prodMk contDiffAt_const)
  exact (contDiffAt_det c).continuousAt.eventually_ne
    (Complex.slitPlane_ne_zero (b.fieldMetric_det hz))

theorem fieldMetric_eq (b : a.Potential) (hZ : ContDiffAt ℂ 5 Z z)
    {t : ℝ} (hz : fieldStep Z t z ∈ (a.e i).source) :
    b.fieldMetric i Z t z =
      jac (fieldStep Z t) z * b.metric i (fieldStep Z t z) * (jac (fieldStep Z t) z)ᴴ :=
  gram_pullback ((fieldStep_smooth hZ t).of_le (by norm_num))
    ((b.smooth_at hz).of_le (by norm_num))

omit [DecidableEq ι] in
theorem fieldStep_mem (hz : z ∈ (a.e i).source) (Z : (ι → ℂ) → (ι → ℂ)) :
    ∀ᶠ t in 𝓝 (0 : ℝ), fieldStep Z t z ∈ (a.e i).source := by
  apply (fieldStep_deriv Z z).continuousAt.eventually
  exact (a.e i).open_source.mem_nhds (by simpa only [fieldStep_zero, id_eq])

theorem fieldMetric_scalar (hb : b.Smooth) (hz : z ∈ (a.e i).source)
    (hZ : ContDiffAt ℂ 5 Z z) :
    ∀ᶠ t in 𝓝 (0 : ℝ), relativeReal (b.fieldMetric i Z t z)
      (-gram X Y (logDet (b.fieldMetric i Z t)) z) =
        b.scalarCurvature (a.e i (fieldStep Z t z)) := by
  have c : ContDiffAt ℝ 3 (Function.uncurry fun t => logDet (b.fieldMetric i Z t)) (0,z) :=
    contDiff_logDet (fieldMetric_joint hb hz hZ) (b.fieldMetric_det hz)
  have s : ContinuousAt (fun t : ℝ => (t,z)) 0 := continuousAt_id.prodMk continuousAt_const
  filter_upwards [fieldStep_mem hz Z, fieldMetric_ne hb hz hZ,
    s.eventually (c.eventually (by simp))] with t ht dn ct
  have smooth : ContDiffAt ℝ 2 (logDet (b.fieldMetric i Z t)) z :=
    (ct.of_le (show (2 : WithTop ℕ∞) ≤ 3 by norm_num)).comp z
      (contDiffAt_const.prodMk contDiffAt_id)
  have e := b.fieldMetric_eq hZ ht
  have unit : IsUnit (jac (fieldStep Z t) z).det := by
    rw [e, det_mul, det_mul] at dn
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul (left_ne_zero_of_mul dn))
  have hf := (fieldStep_smooth hZ t).of_le (show (3 : WithTop ℕ∞) ≤ 5 by norm_num)
  have r := ricci_pullback hf (b.smooth_logDet ht) smooth (by
    filter_upwards [hZ.eventually (by simp),
      hf.continuousAt.eventually ((a.e i).open_source.mem_nhds ht),
      (jac_det_smooth hf).continuousAt.eventually_ne unit.ne_zero] with y hy hy' hn
    exact ⟨isUnit_iff_ne_zero.mpr hn, (b.metric_det_pos hy').ne', b.fieldMetric_eq hy hy'⟩)
  rw [scalarCurvature, b.traceRicci_chart b ht]
  exact congrArg Complex.re (relative_trace_change unit e r)

end Kahler.ComplexCover.Potential
