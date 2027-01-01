module

public import Kahler.Pluripotential.WeakLeviParts
public import Kahler.LeviTrace
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.UniformSpace.UniformApproximation

/-! # Distributional positivity under local uniform convergence

On the support of the test alone, local uniform convergence gives a
single integrable majorant. No control near the boundary is needed.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Filter Set
open scoped Topology ContDiff

section Test
variable {E : Type*} [TopologicalSpace E] [T2Space E] [MeasurableSpace E] [BorelSpace E]
  {ν : Measure E} [IsLocallyFiniteMeasure ν] {f : ℕ → E → ℝ} {u g : E → ℝ} {K : Set E}

/-- Test a uniform limit against a continuous weight supported on K. -/
theorem tendsto_integral_mul_of_uniformOn (compact : IsCompact K)
    (cu : ContinuousOn u K) (cf : ∀ n, ContinuousOn (f n) K)
    (lim : TendstoUniformlyOn f u atTop K) (cg : Continuous g) (sub : Function.support g ⊆ K) :
    Tendsto (fun n => ∫ x, f n x * g x ∂ν) atTop (𝓝 (∫ x, u x * g x ∂ν)) := by
  have eq (v : E → ℝ) : (∫ x in K, v x * g x ∂ν) = ∫ x, v x * g x ∂ν :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [show g x = 0 from not_not.mp fun h => hx (sub h),mul_zero]
  simp_rw [← eq]
  refine tendsto_integral_filter_of_dominated_convergence (fun x => (‖u x‖ + 1) * ‖g x‖)
    (Eventually.of_forall fun n =>
      ((cf n).mul cg.continuousOn).aestronglyMeasurable compact.measurableSet) ?_
    (((cu.norm.add continuousOn_const).mul cg.norm.continuousOn).integrableOn_compact compact) ?_
  · filter_upwards [Metric.tendstoUniformlyOn_iff.mp lim 1 one_pos] with n hn
    filter_upwards [ae_restrict_mem compact.measurableSet] with x hx
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have near := hn x hx
    rw [dist_comm, dist_eq_norm] at near
    calc
      ‖f n x‖ = ‖u x + (f n x - u x)‖ := by rw [add_sub_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add le_rfl near.le)
  · filter_upwards [ae_restrict_mem compact.measurableSet] with x hx
    exact (lim.tendsto_at hx).mul_const _

end Test

theorem ContinuousWeakPSHOn.of_locally_uniform {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [MeasurableSpace E] [BorelSpace E]
    {ν : Measure E} [IsLocallyFiniteMeasure ν] {U : Set E} {f : ℕ → E → ℝ} {u : E → ℝ}
    (h : ∀ n, ContinuousWeakPSHOn ν U (f n)) (lim : TendstoLocallyUniformlyOn f u atTop U) :
    ContinuousWeakPSHOn ν U u := by
  have cont := lim.continuousOn (Eventually.of_forall fun n => (h n).cont).frequently
  refine ⟨cont,?_⟩
  intro v g hg compact sub pos
  have conv := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
    compact.isCompact).mp (lim.mono sub)
  exact ge_of_tendsto' (tendsto_integral_mul_of_uniformOn compact.isCompact (cont.mono sub)
    (fun n => (h n).cont.mono sub) conv (continuous_lineTrace v (hg.of_le (by simp)))
    (support_lineTrace_subset v g)) fun n => (h n).nonneg v g hg compact sub pos

theorem ContinuousPSHOn.weak_of_classical {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure] {U : Set (ι → ℂ)} {u : (ι → ℂ) → ℝ}
    (p : ContinuousPSHOn U u) (op : IsOpen U) (d : ContDiffOn ℝ 2 u U) :
    ContinuousWeakPSHOn ν U u :=
  ContinuousWeakPSHOn.of_classical ν op d ((continuousPSHOn_iff_lineTrace op d).mp p)

end Kahler
