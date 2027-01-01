module

public import Kahler.CoverApproximation
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Tactic.NormNum

/-! # Chart differentials of twice differentiable tests

Keep the full differential as a single cotangent-valued L² class.
Its evaluation in any constant real direction is a continuous linear
operation. The chart domain may be any relatively compact open set.
-/
@[expose] public section
noncomputable section
namespace Kahler
open MeasureTheory Set

theorem norm_toL2_sq {Y E : Type*} [MeasurableSpace Y] [NormedAddCommGroup E]
    {μ : Measure Y} {f : Y → E} (h : MemLp f 2 μ) :
    ‖h.toLp f‖ ^ 2 = ∫ y, ‖f y‖ ^ 2 ∂μ := by
  rw [Lp.norm_toLp, toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal
    (by norm_num) (by norm_num) h.aestronglyMeasurable]
  norm_num
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]

/-- On a relatively compact set a continuous extension to the closure
gives every Lᵖ bound, including p = ∞. No measurability of U is needed. -/
theorem memLp_of_continuousOn_closure {Y F : Type*} [TopologicalSpace Y] [T2Space Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] [NormedAddCommGroup F]
    [SecondCountableTopologyEither Y F] (ν : Measure Y) [IsFiniteMeasureOnCompacts ν] {U : Set Y}
    (hd : IsCompact (closure U)) {g : Y → F} (h : ContinuousOn g (closure U))
    {p : ENNReal} : MemLp g p (ν.restrict U) := by
  obtain ⟨B,cap⟩ := hd.exists_bound_of_continuousOn h
  let : IsFiniteMeasure (ν.restrict (closure U)) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hd.measure_lt_top⟩
  exact MemLp.mono_measure (Measure.restrict_mono subset_closure le_rfl)
    (MemLp.of_bound (h.aestronglyMeasurable hd.measurableSet) B
      ((ae_restrict_mem hd.measurableSet).mono cap))

namespace ComplexCover
variable {ι κ X : Type*} [Fintype ι] [TopologicalSpace X]
  {a : ComplexCover ι κ X} (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
  (i : κ) {U : Set (ι → ℂ)} (op : IsOpen U) (hd : IsCompact (closure U))
  (sub : closure U ⊆ (a.e i).source)
local notation "W" => (ι → ℂ)

include hd sub in
theorem test_fderiv_memLp (ξ : a.Test) :
    MemLp (fderiv ℝ (ξ.val ∘ a.e i)) 2 (ν.restrict U) :=
  memLp_of_continuousOn_closure ν hd
    (((a.smooth ξ i).continuousOn_fderiv_of_isOpen (a.e i).open_source (by norm_num)).mono sub)

include sub in
private theorem test_diff_at (ξ : a.Test) {y : W} (hy : y ∈ U) :
    DifferentiableAt ℝ (ξ.val ∘ a.e i) y :=
  ((a.smooth ξ i).contDiffAt ((a.e i).open_source.mem_nhds (sub (subset_closure hy)))).differentiableAt
    (by norm_num)

def testDifferential (op : IsOpen U) (hd : IsCompact (closure U))
    (sub : closure U ⊆ (a.e i).source) :
    a.Test →ₗ[ℝ] Lp (W →L[ℝ] ℝ) 2 (ν.restrict U) where
  toFun ξ := (test_fderiv_memLp ν i hd sub ξ).toLp _
  map_add' ξ η := by
    apply Lp.ext
    refine (test_fderiv_memLp ν i hd sub (ξ + η)).coeFn_toLp.trans
      (Filter.EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm)
    filter_upwards [ae_restrict_mem op.measurableSet, (test_fderiv_memLp ν i hd sub ξ).coeFn_toLp,
      (test_fderiv_memLp ν i hd sub η).coeFn_toLp] with y hy hξ hη
    rw [Pi.add_apply, hξ, hη]
    exact fderiv_add (test_diff_at i sub ξ hy) (test_diff_at i sub η hy)
  map_smul' c ξ := by
    apply Lp.ext
    refine (test_fderiv_memLp ν i hd sub (c • ξ)).coeFn_toLp.trans
      (Filter.EventuallyEq.trans ?_ (Lp.coeFn_smul c _).symm)
    filter_upwards [ae_restrict_mem op.measurableSet, (test_fderiv_memLp ν i hd sub ξ).coeFn_toLp]
      with y hy hξ
    rw [Pi.smul_apply, hξ]
    exact fderiv_const_smul (test_diff_at i sub ξ hy) c

theorem testDifferential_ae (ξ : a.Test) :
    testDifferential ν i op hd sub ξ =ᵐ[ν.restrict U] fderiv ℝ (ξ.val ∘ a.e i) :=
  (test_fderiv_memLp ν i hd sub ξ).coeFn_toLp

theorem testDifferential_norm_sq (ξ : a.Test) :
    ‖testDifferential ν i op hd sub ξ‖ ^ 2 =
      ∫ y in U, ‖fderiv ℝ (ξ.val ∘ a.e i) y‖ ^ 2 ∂ν :=
  norm_toL2_sq (test_fderiv_memLp ν i hd sub ξ)

end ComplexCover
end Kahler
