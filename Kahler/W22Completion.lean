module

public import Kahler.Sobolev.SurfaceNorm
public import Kahler.TestLpDensity
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.Analysis.Normed.Operator.Extend
import Kahler.CoverPartition
import Mathlib.Tactic.Linarith

/-! # Completion in the real background W²,² norm

Use a separate copy of fourth-order tests for each metric and volume.
The L² inclusion and the complex Laplacian extend simultaneously. The
Laplacian is determined by testing the L² representative, and the
elliptic estimate then makes the inclusion injective on the completion.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open MeasureTheory UniformSpace
open scoped RealInnerProductSpace

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X]
  {a : ComplexCover ι κ X} (b : a.Potential)
  (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

/-- A distinct normed copy for each background. -/
def W22Core (_ : a.Potential) (_ : Measure (ι → ℂ)) := ↥a.Test4

instance : AddCommGroup (b.W22Core ν) := inferInstanceAs (AddCommGroup ↥a.Test4)
instance : Module ℝ (b.W22Core ν) := inferInstanceAs (Module ℝ ↥a.Test4)

def w22CoreEquiv : a.Test4 ≃ₗ[ℝ] b.W22Core ν := LinearEquiv.refl ℝ _

variable [Fintype κ] [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]

def w22CoreNorm : AddGroupNorm (b.W22Core ν) where
  toAddGroupSeminorm := ((b.w22Seminorm ν).comp
    (Submodule.inclusion (show a.Test4 ≤ a.Test from fun v hv => Test4.twice ⟨v,hv⟩))).toAddGroupSeminorm
  eq_zero_of_map_eq_zero' z h :=
    Subtype.ext ((b.sobolevW22_eq_zero_iff ν (Test4.twice ((b.w22CoreEquiv ν).symm z))).mp h)

instance : NormedAddCommGroup (b.W22Core ν) := (b.w22CoreNorm ν).toNormedAddCommGroup

instance : NormedSpace ℝ (b.W22Core ν) where
  toModule := inferInstanceAs (Module ℝ (b.W22Core ν))
  norm_smul_le c z :=
    (b.sobolevW22_smul ν (Test4.twice ((b.w22CoreEquiv ν).symm z)) c).le

abbrev W22 := Completion (b.W22Core ν)

def toW22 : a.Test4 →ₗ[ℝ] b.W22 ν :=
  (Completion.toComplₗᵢ : b.W22Core ν →ₗᵢ[ℝ] b.W22 ν).toLinearMap.comp
    (b.w22CoreEquiv ν).toLinearMap

theorem norm_toW22 (z : a.Test4) :
    ‖b.toW22 ν z‖ = b.sobolevW22 ν z.val :=
  Completion.norm_coe (b.w22CoreEquiv ν z)

theorem denseRange_toW22 : DenseRange (b.toW22 ν) :=
  Completion.denseRange_coe.comp (b.w22CoreEquiv ν).surjective.denseRange
    (Completion.continuous_coe _)

local notation "μ" => b.probability ν

/-- The complex Laplacian with the same sign as the metric trace. -/
def test4LapL2 : a.Test4 →ₗ[ℝ] Lp ℝ 2 μ :=
  (ContinuousMap.toLp 2 μ ℝ).toLinearMap.comp ((Form.metric b).contractTest b)

theorem test4LapL2_ae (z : a.Test4) :
    ⇑(b.test4LapL2 ν z) =ᵐ[μ] b.laplacian z.val :=
  (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ ((Form.metric b).contractTest b z)).trans
    (ae_of_all _ (Form.contractTest_metric b z))

private theorem norm_test4ToL2_sq (z : a.Test4) :
    ‖a.test4ToLp μ 2 z‖ ^ 2 = ∫ x, z.val x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [a.coeFn_test4ToLp μ 2 z] with x h
  rw [Real.inner_apply, h, sq]

theorem norm_test4LapL2_sq (z : a.Test4) :
    ‖b.test4LapL2 ν z‖ ^ 2 = ∫ x, b.laplacian z.val x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [b.test4LapL2_ae ν z] with x h
  rw [Real.inner_apply, h, sq]

theorem toW22_lower (z : a.Test4) :
    ‖a.test4ToLp μ 2 z‖ ^ 2 + 2 * ‖b.test4LapL2 ν z‖ ^ 2 ≤ ‖b.toW22 ν z‖ ^ 2 := by
  rw [b.norm_toW22, b.sobolevW22_sq, b.integral_normalHessianSq a.cutoffs ν,
    b.norm_test4ToL2_sq, b.norm_test4LapL2_sq]
  linarith only [b.dirichlet_nonneg ν z.val, b.lichnerowiczEnergy_nonneg ν z.val]

private theorem w22_test_value (z : a.Test4) :
    ‖a.test4ToLp μ 2 z‖ ≤ 1 * ‖b.toW22 ν z‖ := by
  rw [one_mul]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  linarith only [b.toW22_lower ν z, sq_nonneg ‖b.test4LapL2 ν z‖]

private theorem w22_test_lap (z : a.Test4) :
    ‖b.test4LapL2 ν z‖ ≤ 1 * ‖b.toW22 ν z‖ := by
  rw [one_mul]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  linarith only [b.toW22_lower ν z, sq_nonneg ‖a.test4ToLp μ 2 z‖, sq_nonneg ‖b.test4LapL2 ν z‖]

def w22ToL2 : b.W22 ν →L[ℝ] Lp ℝ 2 μ :=
  (a.test4ToLp μ 2).extendOfNorm (b.toW22 ν)

def w22Lap : b.W22 ν →L[ℝ] Lp ℝ 2 μ :=
  (b.test4LapL2 ν).extendOfNorm (b.toW22 ν)

@[simp] theorem w22ToL2_test (z : a.Test4) :
    b.w22ToL2 ν (b.toW22 ν z) = a.test4ToLp μ 2 z :=
  LinearMap.extendOfNorm_eq (b.denseRange_toW22 ν) ⟨1,b.w22_test_value ν⟩ z

@[simp] theorem w22Lap_test (z : a.Test4) :
    b.w22Lap ν (b.toW22 ν z) = b.test4LapL2 ν z :=
  LinearMap.extendOfNorm_eq (b.denseRange_toW22 ν) ⟨1,b.w22_test_lap ν⟩ z

theorem w22Lap_test_ae (z : a.Test4) :
    ⇑(b.w22Lap ν (b.toW22 ν z)) =ᵐ[μ] b.laplacian z.val := by
  rw [b.w22Lap_test]
  exact b.test4LapL2_ae ν z

theorem w22ToL2_norm : ‖b.w22ToL2 ν‖ ≤ 1 :=
  LinearMap.opNorm_extendOfNorm_le (b.denseRange_toW22 ν) zero_le_one (b.w22_test_value ν)

/-- The lower bound retains the factor two from the real Hessian. -/
theorem w22_lower (x : b.W22 ν) :
    ‖b.w22ToL2 ν x‖ ^ 2 + 2 * ‖b.w22Lap ν x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  refine (b.denseRange_toW22 ν).induction_on x (isClosed_le
    (((b.w22ToL2 ν).continuous.norm.pow 2).add (((b.w22Lap ν).continuous.norm.pow 2).const_mul 2))
    (continuous_norm.pow 2)) ?_
  intro z
  rw [b.w22ToL2_test, b.w22Lap_test]
  exact b.toW22_lower ν z

theorem w22_upper :
    ∃ E : ℝ, 0 < E ∧ ∀ x : b.W22 ν, ‖x‖ ≤ E * (‖b.w22ToL2 ν x‖ + ‖b.w22Lap ν x‖) := by
  obtain ⟨E,pos,cap⟩ := b.sobolevW22_bound_test4 a.cutoffs ν
  refine ⟨E,pos,fun x => (b.denseRange_toW22 ν).induction_on x (isClosed_le continuous_norm
    (((b.w22ToL2 ν).continuous.norm.add (b.w22Lap ν).continuous.norm).const_mul E)) ?_⟩
  intro z
  rw [b.w22ToL2_test, b.w22Lap_test, b.norm_toW22]
  have h := cap z
  rw [← b.norm_test4ToL2_sq, ← b.norm_test4LapL2_sq,
    Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h
  exact h

private theorem inner_test_lap (z w : a.Test4) :
    ⟪a.test4ToLp μ 2 z, b.test4LapL2 ν w⟫ = -b.pairing ν z.val w.val := by
  rw [L2.inner_def, pairing, neg_neg]
  apply integral_congr_ae
  filter_upwards [a.coeFn_test4ToLp μ 2 z, b.test4LapL2_ae ν w] with x h e
  rw [Real.inner_apply,h,e]

theorem w22Lap_symmetric (x y : b.W22 ν) :
    ⟪b.w22ToL2 ν x, b.w22Lap ν y⟫ = ⟪b.w22Lap ν x, b.w22ToL2 ν y⟫ := by
  have v := (b.w22ToL2 ν).continuous
  have l := (b.w22Lap ν).continuous
  refine (b.denseRange_toW22 ν).induction_on₂ (isClosed_eq
    ((v.comp continuous_fst).inner (l.comp continuous_snd))
    ((l.comp continuous_fst).inner (v.comp continuous_snd))) ?_ x y
  intro z w
  rw [b.w22ToL2_test, b.w22Lap_test, b.w22Lap_test, b.w22ToL2_test,
    real_inner_comm (a.test4ToLp μ 2 w), b.inner_test_lap, b.inner_test_lap,
    b.pairing_comm a.cutoffs ν (Test4.twice z) (Test4.twice w)]

theorem w22ToL2_injective : Function.Injective (b.w22ToL2 ν) := by
  intro x y h
  have eq : b.w22Lap ν x = b.w22Lap ν y := by
    apply (a.denseRange_test4ToLp μ (p := 2) (by simp)).eq_of_inner_right ℝ
    intro z
    rw [← b.w22ToL2_test, b.w22Lap_symmetric, b.w22Lap_symmetric, h]
  obtain ⟨_,_,bound⟩ := b.w22_upper ν
  have cap := bound (x-y)
  rw [map_sub, map_sub, h, eq, sub_self, sub_self, norm_zero, add_zero, mul_zero] at cap
  exact sub_eq_zero.mp (norm_le_zero_iff.mp cap)

end Kahler.ComplexCover.Potential
