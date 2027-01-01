module

public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-! # Integration by parts for locally Lipschitz complex scalars

Extend the function from one compact neighborhood of the test support.
Only equality of germs on that support is used, so the Lipschitz constant
of the extension does not enter the resulting identity. Real projection
of each factor gives the bilinear complex distribution pairing.
-/

@[expose] public section
namespace Kahler
open Set MeasureTheory Metric Filter
open scoped ContDiff Topology NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (ν : Measure E) [ν.IsAddHaarMeasure]
  {U : Set E} {f ψ : E → ℂ}

theorem locallyIntegrableOn_fderiv_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {g : E → F} (op : IsOpen U)
    (hf : LocallyLipschitzOn U g) (v : E) :
    LocallyIntegrableOn (fun x => fderiv ℝ g x v) U ν := by
  borelize F
  intro x hx
  obtain ⟨C,S,hS,lip⟩ := hf hx
  rw [op.nhdsWithin_eq hx] at hS ⊢
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp hS
  refine ⟨ball x r, ball_mem_nhds x hr, IntegrableOn.of_bound measure_ball_lt_top
    (measurable_fderiv_apply_const ℝ g v).aestronglyMeasurable (C * ‖v‖) ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
  exact (fderiv ℝ g y).le_of_opNorm_le
    (norm_fderiv_le_of_lipschitzOn ℝ (isOpen_ball.mem_nhds hy) (lip.mono sub)) v

private theorem projected_parts {C : ℝ≥0} (hf : LipschitzWith C f)
    (smooth : ContDiff ℝ ∞ ψ) (compact : HasCompactSupport ψ)
    (v : E) (A B : ℂ →L[ℝ] ℝ) :
    (∫ x, A (fderiv ℝ f x v) * B (ψ x) ∂ν) =
      -(∫ x, A (f x) * B (fderiv ℝ ψ x v) ∂ν) := by
  obtain ⟨_,lip⟩ := smooth.lipschitzWith_of_hasCompactSupport compact (by simp)
  have formula := (A.lipschitzWith.comp hf).integral_lineDeriv_mul_eq (μ := ν)
    (B.lipschitzWith.comp lip) (compact.comp_left (map_zero B)) v
  refine Eq.trans ?_ (formula.trans ?_)
  · apply integral_congr_ae
    filter_upwards [hf.ae_differentiableAt (μ := ν)] with x h
    rw [(A.differentiableAt.comp x h).lineDeriv_eq_fderiv,
      (A.hasFDerivAt.comp x h.hasFDerivAt).fderiv]
    rfl
  · rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards with x
    have d := smooth.differentiable (by simp) x
    rw [(B.differentiableAt.comp x d).lineDeriv_eq_fderiv,
      (B.hasFDerivAt.comp x d.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply]
    simp only [Function.comp_apply, map_neg, mul_neg, mul_comm]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ν.IsAddHaarMeasure] in
private theorem integral_components {g : E → ℂ} (hf : LocallyIntegrable f ν)
    (hg : Continuous g) (compact : HasCompactSupport g) :
    (∫ x, f x * g x ∂ν).re =
      (∫ x, (f x).re * (g x).re ∂ν) - (∫ x, (f x).im * (g x).im ∂ν) ∧
    (∫ x, f x * g x ∂ν).im =
      (∫ x, (f x).re * (g x).im ∂ν) + (∫ x, (f x).im * (g x).re ∂ν) := by
  have int : Integrable (fun x => f x * g x) ν :=
    hf.integrable_smul_right_of_hasCompactSupport hg compact
  have ip (A B : ℂ →L[ℝ] ℝ) : Integrable (fun x => A (f x) * B (g x)) ν := by
    have h := locallyIntegrableOn_univ.mp
      (A.locallyIntegrableOn_comp (locallyIntegrableOn_univ.mpr hf))
    exact h.integrable_smul_right_of_hasCompactSupport
      (B.continuous.comp hg) (compact.comp_left (map_zero B))
  constructor
  · rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm int]
    simp only [Complex.reCLM_apply, Complex.mul_re]
    exact integral_sub (ip Complex.reCLM Complex.reCLM) (ip Complex.imCLM Complex.imCLM)
  · rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm int]
    simp only [Complex.imCLM_apply, Complex.mul_im]
    exact integral_add (ip Complex.reCLM Complex.imCLM) (ip Complex.imCLM Complex.reCLM)

private theorem global_parts {C : ℝ≥0} (hf : LipschitzWith C f)
    (smooth : ContDiff ℝ ∞ ψ) (compact : HasCompactSupport ψ) (v : E) :
    (∫ x, fderiv ℝ f x v * ψ x ∂ν) =
      -(∫ x, f x * fderiv ℝ ψ x v ∂ν) := by
  have il := locallyIntegrableOn_univ.mp (locallyIntegrableOn_fderiv_apply ν isOpen_univ
    hf.locallyLipschitz.locallyLipschitzOn v)
  have left := integral_components ν il smooth.continuous compact
  have right := integral_components ν hf.continuous.locallyIntegrable
    ((smooth.continuous_fderiv (by simp)).clm_apply continuous_const)
    (compact.fderiv_apply ℝ v)
  have pair := projected_parts ν hf smooth compact v
  apply Complex.ext
  · rw [Complex.neg_re, left.1, right.1]
    refine (congrArg₂ (· - ·) (pair Complex.reCLM Complex.reCLM)
      (pair Complex.imCLM Complex.imCLM)).trans ?_
    rw [neg_sub_neg, neg_sub]
    rfl
  · rw [Complex.neg_im, left.2, right.2, neg_add]
    exact congrArg₂ (· + ·) (pair Complex.reCLM Complex.imCLM)
      (pair Complex.imCLM Complex.reCLM)

/-- Integration by parts in a constant real direction, with no boundary
condition on the locally Lipschitz factor. -/
theorem integral_fderiv_mul_eq (op : IsOpen U) (hf : LocallyLipschitzOn U f)
    (smooth : ContDiff ℝ ∞ ψ) (compact : HasCompactSupport ψ)
    (sub : tsupport ψ ⊆ U) (v : E) :
    (∫ x in U, fderiv ℝ f x v * ψ x ∂ν) = -(∫ x in U, f x * fderiv ℝ ψ x v ∂ν) := by
  obtain ⟨K,ck,near,inside⟩ := exists_compact_between compact.isCompact op sub
  obtain ⟨C,lip⟩ := (hf.mono inside).exists_lipschitzOnWith_of_compact ck
  obtain ⟨F,hF,eq⟩ := lip.extend_finite_dimension
  have L (x) : fderiv ℝ f x v * ψ x = fderiv ℝ F x v * ψ x := by
    by_cases hx : x ∈ tsupport ψ
    · have e : f =ᶠ[𝓝 x] F := eq.eventuallyEq.filter_mono
        (le_principal_iff.mpr (mem_interior_iff_mem_nhds.mp (near hx)))
      rw [e.fderiv_eq]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have R (x) : f x * fderiv ℝ ψ x v = F x * fderiv ℝ ψ x v := by
    by_cases hx : x ∈ tsupport ψ
    · rw [eq (interior_subset (near hx))]
    · simp [fderiv_of_notMem_tsupport ℝ hx]
  simp_rw [L,R]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := U),
    setIntegral_eq_integral_of_forall_compl_eq_zero (s := U)]
  · exact global_parts ν hF smooth compact v
  · intro x hx
    simp [fderiv_of_notMem_tsupport ℝ (mt (@sub x) hx)]
  · intro x hx
    simp [image_eq_zero_of_notMem_tsupport (mt (@sub x) hx)]

end Kahler
