module

public import Kahler.FieldCurvature
public import Kahler.GradientPrimitive
public import Kahler.GradientActionChart
import Mathlib.Tactic.Ring

/-! # Transporting a holomorphic gradient potential

The vector field is fixed by the anchor metric k. In a second metric
with local potentials V + φ the velocity becomes u + Zφ. This uses
only the local potential identity, no integration along a path.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open Filter ComplexCoordinates ComplexHessian
open PotentialChart (complexify smooth_complexify)
open scoped Topology ContDiff

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} {k b : a.Potential} {i : κ} {y : ι → ℂ}
  {u δ : a.Test4} {f φ : M → ℝ}

def halfGradient (k : a.Potential) (u : a.Test4) (i : κ) (z : ι → ℂ) :=
  (1/2 : ℝ) • k.chartMetricGradient u.val i z

theorem halfGradient_action (k : a.Potential) (u : a.Test4) (hf : a.Twice f)
    (hy : y ∈ (a.e i).source) :
    fderiv ℝ (f ∘ a.e i) y (k.halfGradient u i y) = k.gradientAction u.val f (a.e i y) := by
  rw [halfGradient, map_smul, k.gradientAction_chart (Test4.twice u) hf hy, smul_eq_mul]
  ring

variable (hol : ∀ i, DifferentiableOn ℂ (k.chartMetricGradient u.val i) (a.e i).source)
include hol

theorem halfGradient_smooth (hy : y ∈ (a.e i).source) :
    ContDiffAt ℂ ∞ (k.halfGradient u i) y := by
  have h := (smooth_of_complex_differentiable (a.e i).open_source (hol i)).contDiffAt
    ((a.e i).open_source.mem_nhds hy)
  change ContDiffAt ℂ ∞ (fun z => ((1/2 : ℝ) : ℂ) • k.chartMetricGradient u.val i z) y
  exact (contDiffAt_const (c := ((1/2 : ℝ) : ℂ))).smul h

theorem smooth_gradientAction (hf : a.SmoothScalar f) :
    a.SmoothScalar (k.gradientAction u.val f) := by
  intro i
  have hf' : a.Twice f := fun j => (hf j).of_le (by simp)
  refine ContDiffOn.congr (f := fun y => fderiv ℝ (f ∘ a.e i) y (k.halfGradient u i y)) ?_
    (fun _ hy => (k.halfGradient_action u hf' hy).symm)
  intro y hy
  have d := ((hf i).contDiffAt ((a.e i).open_source.mem_nhds hy)).fderiv_right
    (m := ∞) (by simp)
  exact (d.clm_apply ((halfGradient_smooth hol hy).restrict_scalars ℝ)).contDiffWithinAt

theorem halfGradient_velocity (i : κ) : k.FieldVelocity i (k.halfGradient u i) u :=
  fun _ hy => k.gram_gradient_potential (Test4.twice u) hol hy

theorem Represents.gradient_velocity (rep : k.Represents b φ)
    (dδ : δ.val = k.gradientAction u.val φ) (i : κ) :
    b.FieldVelocity i (k.halfGradient u i) (u + δ) := by
  intro y hy
  have hφ : a.Twice φ := fun j => (rep.smooth j).of_le (by norm_num)
  have nh := (a.e i).open_source.mem_nhds hy
  have eq : (fun z => fderiv ℝ (b.localPotential i) z (k.halfGradient u i z)) =ᶠ[𝓝 y]
      (fun z => fderiv ℝ (k.localPotential i) z (k.halfGradient u i z)) +
        complexify (δ.val ∘ a.e i) := by
    filter_upwards [nh] with z hz
    have e : b.localPotential i =ᶠ[𝓝 z]
        k.localPotential i + complexify (φ ∘ a.e i) := by
      filter_upwards [(a.e i).open_source.mem_nhds hz] with p hp
      change (b.v i p : ℂ) = (k.v i p : ℂ) + (φ (a.e i p) : ℂ)
      rw [← rep i p hp, Complex.ofReal_sub, add_sub_cancel]
    have dv := ((hφ i).contDiffAt ((a.e i).open_source.mem_nhds hz)).differentiableAt
      (by norm_num)
    have dc := Complex.ofRealCLM.differentiableAt.comp z dv
    erw [e.fderiv_eq, fderiv_add ((k.smooth_at hz).differentiableAt (by norm_num)) dc,
      _root_.add_apply, Pi.add_apply, dδ]
    erw [fderiv_comp _ Complex.ofRealCLM.differentiableAt dv, ContinuousLinearMap.fderiv,
      ContinuousLinearMap.comp_apply, k.halfGradient_action u hφ hz]
    rfl
  have smooth := ((k.smooth_at hy).fderiv_right (m := 2) (by norm_num)).clm_apply
    (((halfGradient_smooth hol hy).restrict_scalars ℝ).of_le (by simp))
  have cd := (smooth_complexify (Test4.twice δ i)).contDiffAt nh
  rw [gram_congr X Y eq, gram_add X Y smooth cd, halfGradient_velocity hol i y hy]
  change ComplexHessian.gram X Y (complexify (u.val ∘ a.e i)) y + _ =
    ComplexHessian.gram X Y (complexify ((u + δ).val ∘ a.e i)) y
  rw [← gram_add X Y ((smooth_complexify (Test4.twice u i)).contDiffAt nh) cd]
  congr 2
  funext z
  exact (Complex.ofReal_add _ _).symm

end Kahler.ComplexCover.Potential
