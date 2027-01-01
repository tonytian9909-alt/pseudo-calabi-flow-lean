module

public import Kahler.Pluripotential.WeakLevi
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.NormNum

/-! # Moving the real plane Laplacian onto a test function

Only the compactly supported test and its derivatives need global
regularity. The other factor is used on the open coordinate domain.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Set

section Real
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (ν : Measure E) [ν.IsAddHaarMeasure]
  {U : Set E} {u g : E → ℝ}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem integrable_mul_local_test (hu : ContinuousOn u U) (hg : Continuous g)
    (compact : HasCompactSupport g) (sub : tsupport g ⊆ U) :
    Integrable (fun x => u x * g x) ν :=
  (integrableOn_iff_integrable_of_support_subset
    ((Function.support_mul_subset_right u g).trans (subset_tsupport g))).mp
    (((hu.mono sub).mul hg.continuousOn).integrableOn_compact compact)

private theorem parts (op : IsOpen U) (hu : ContDiffOn ℝ 1 u U) (hg : ContDiff ℝ 1 g)
    (compact : HasCompactSupport g) (sub : tsupport g ⊆ U) (v : E) :
    Integrable (fun x => u x * fderiv ℝ g x v) ν ∧
    Integrable (fun x => fderiv ℝ u x v * g x) ν ∧
    (∫ x, u x * fderiv ℝ g x v ∂ν) = -(∫ x, fderiv ℝ u x v * g x ∂ν) := by
  have left := integrable_mul_local_test ν hu.continuousOn
    ((hg.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := v)))
    (compact.fderiv_apply ℝ v) ((tsupport_fderiv_apply_subset ℝ v).trans sub)
  have right := integrable_mul_local_test ν
    ((hu.continuousOn_fderiv_of_isOpen op le_rfl).clm_apply (continuousOn_const (c := v)))
    hg.continuous compact sub
  exact ⟨left, right, integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable right left
    (integrable_mul_local_test ν hu.continuousOn hg.continuous compact sub)
    (fun _ hx => (hu.contDiffAt (op.mem_nhds (sub hx))).differentiableAt one_ne_zero)
    (fun x _ => hg.differentiable one_ne_zero x)⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem directional_second {x : E} (hu : ContDiffAt ℝ 2 u x) (v w : E) :
    fderiv ℝ (fun z => fderiv ℝ u z v) x w = fderiv ℝ (fderiv ℝ u) x w v := by
  have d := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [fderiv_clm_apply d (differentiableAt_const v)]
  simp

/-- Two integrations by parts in arbitrary constant real directions.
The integrability conclusions permit summation over directions. -/
theorem second_direction_parts (op : IsOpen U) (hu : ContDiffOn ℝ 2 u U)
    (hg : ContDiff ℝ 2 g) (compact : HasCompactSupport g) (sub : tsupport g ⊆ U) (v w : E) :
    Integrable (fun x => u x * fderiv ℝ (fderiv ℝ g) x v w) ν ∧
    Integrable (fun x => fderiv ℝ (fderiv ℝ u) x w v * g x) ν ∧
    (∫ x, u x * fderiv ℝ (fderiv ℝ g) x v w ∂ν) =
      ∫ x, fderiv ℝ (fderiv ℝ u) x w v * g x ∂ν := by
  have dg : ContDiff ℝ 1 (fun x => fderiv ℝ g x w) :=
    (hg.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have du : ContDiffOn ℝ 1 (fun x => fderiv ℝ u x v) U :=
    (hu.fderiv_of_isOpen op (m := 1) (by norm_num)).clm_apply contDiffOn_const
  obtain ⟨L, _, first⟩ := parts ν op (hu.of_le (by norm_num)) dg
    (compact.fderiv_apply ℝ w) ((tsupport_fderiv_apply_subset ℝ w).trans sub) v
  obtain ⟨_, R, second⟩ := parts ν op du (hg.of_le (by norm_num)) compact sub w
  have eq (x : E) : fderiv ℝ (fun z => fderiv ℝ u z v) x w * g x =
      fderiv ℝ (fderiv ℝ u) x w v * g x := by
    by_cases hx : x ∈ tsupport g
    · rw [directional_second (hu.contDiffAt (op.mem_nhds (sub hx)))]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  simp only [fun x => directional_second (hg.contDiffAt (x := x)) w v] at L first
  simp only [eq] at R second
  exact ⟨L, R, first.trans ((congrArg Neg.neg second).trans (neg_neg _))⟩

end Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem continuous_lineTrace (v : E) {g : E → ℝ} (hg : ContDiff ℝ 2 g) :
    Continuous (lineTrace v g) := by
  have d := (hg.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
  exact ((d.clm_apply continuous_const).clm_apply continuous_const).add
    ((d.clm_apply continuous_const).clm_apply continuous_const)

theorem support_lineTrace_subset (v : E) (g : E → ℝ) :
    Function.support (lineTrace v g) ⊆ tsupport g := by
  intro x hx
  by_contra off
  have h0 : x ∉ tsupport (fderiv ℝ g) := fun hx => off (tsupport_fderiv_subset ℝ hx)
  have h := fderiv_of_notMem_tsupport ℝ h0
  exact hx (by simp [lineTrace, h])

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (ν : Measure E) [ν.IsAddHaarMeasure] {U : Set E} {u g : E → ℝ}

theorem integral_mul_lineTrace (op : IsOpen U) (reg : ContDiffOn ℝ 2 u U)
    (hg : ContDiff ℝ 2 g) (compact : HasCompactSupport g) (sub : tsupport g ⊆ U) (v : E) :
    (∫ x, u x * lineTrace v g x ∂ν) = ∫ x, lineTrace v u x * g x ∂ν := by
  obtain ⟨a, b, h⟩ := second_direction_parts ν op reg hg compact sub v v
  obtain ⟨c, d, k⟩ := second_direction_parts ν op reg hg compact sub (Complex.I • v) (Complex.I • v)
  simp only [lineTrace, mul_add, add_mul]
  rw [integral_add a c, integral_add b d, h, k]

theorem ContinuousWeakPSHOn.of_classical (op : IsOpen U) (reg : ContDiffOn ℝ 2 u U)
    (pos : ∀ x ∈ U, ∀ v, 0 ≤ lineTrace v u x) : ContinuousWeakPSHOn ν U u := by
  refine ⟨reg.continuousOn, ?_⟩
  intro v g smooth compact sub nn
  rw [integral_mul_lineTrace ν op reg (smooth.of_le (by simp)) compact sub]
  refine integral_nonneg fun x => ?_
  by_cases hx : x ∈ tsupport g
  · exact mul_nonneg (pos x (sub hx) v) (nn x)
  · simp [image_eq_zero_of_notMem_tsupport hx]

end Kahler
