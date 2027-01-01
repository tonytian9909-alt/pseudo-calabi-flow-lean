module

public import Kahler.CurveStep
public import Kahler.CurveSpeed
import Kahler.UpperSpeed

/-! # The chart distance is bounded by the length of any C¹ curve

Work locally at the earlier endpoint of a small chord. The scalar
distance from the original starting point need not be differentiable,
even on a smooth path. Its right slope suffices.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open Set Filter Manifold MeasureTheory
open scoped Bundle Topology Manifold ENNReal

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X]
  {a : ComplexCover ι κ X} (k : a.Potential)
  {γ : ℝ → X} {u v s : ℝ}

local notation "J" => 𝓘(ℝ, ι → ℂ)

/-- No regularity of the initial-point distance function is assumed. -/
theorem curve_right_bound (hs : s ∈ Ico u v) {L : ℝ}
    (hl : k.curveSpeed γ (Icc u v) s < L) :
    letI := a.realAtlas
    ContMDiffWithinAt 𝓘(ℝ) J 1 γ (Icc u v) s →
    ∀ᶠ t in 𝓝[>] s, k.chartDistance (γ s) (γ t) ≤ (t-s) * L := by
  let := a.realAtlas
  intro d
  let i := a.index (γ s)
  have mem : γ s ∈ (a.e i).target := a.mem _
  have near := (a.e i).open_target.mem_nhds mem
  have small : Icc u v ∈ 𝓝[>] s :=
    mem_of_superset (Icc_mem_nhdsGT hs.2) (Icc_subset_Icc hs.1 le_rfl)
  have coord := (a.contMDiffOn_coord i).contMDiffAt near
  have reg := contMDiffWithinAt_iff_contDiffWithinAt.mp (coord.comp_contMDiffWithinAt s d)
  have der := (reg.differentiableWithinAt one_ne_zero).hasDerivWithinAt
  have est := k.chartDistance_curve (i := i) ((a.e i).map_target mem)
    (der.mono_of_mem_nhdsWithin small) hl
  filter_upwards [est,(d.continuousWithinAt.mono_of_mem_nhdsWithin small) near] with t le ht
  simpa only [Function.comp_apply,(a.e i).right_inv mem,(a.e i).right_inv ht] using le

theorem chartDistance_le_integral_speed (link : Chain.Linked k.step) (hu : u < v) :
    letI := a.realAtlas
    ContMDiffOn 𝓘(ℝ) J 1 γ (Icc u v) →
    k.chartDistance (γ u) (γ v) ≤ ∫ t in Icc u v, k.curveSpeed γ (Icc u v) t := by
  let := a.realAtlas
  intro reg
  let f (t : ℝ) := k.chartDistance (γ u) (γ t)
  have cf : ContinuousOn f (Icc u v) :=
    (k.continuous_chartDistance link _).comp_continuousOn reg.continuousOn
  have cg := k.continuousOn_curveSpeed (uniqueDiffOn_Icc hu) reg
  have bound := sub_le_integral_of_right_slope hu.le cf cg (by
    intro s hs L hl
    filter_upwards [k.curve_right_bound hs hl (reg _ (mem_Icc_of_Ico hs))] with t h
    exact (sub_le_iff_le_add'.mpr (Chain.triangle link (γ u) (γ s) (γ t))).trans h)
  have zero : f u = 0 := Chain.diag _ _
  rw [zero,sub_zero,intervalIntegral.integral_of_le hu.le,← integral_Icc_eq_integral_Ioc] at bound
  exact bound

theorem chartDistance_le_pathELength (link : Chain.Linked k.step) (hu : u < v) :
    letI := a.realAtlas
    letI := k.tangentMetric
    ContMDiffOn 𝓘(ℝ) J 1 γ (Icc u v) →
    ENNReal.ofReal (k.chartDistance (γ u) (γ v)) ≤ pathELength J γ u v := by
  let := a.realAtlas
  let := k.tangentMetric
  intro reg
  have bound := k.chartDistance_le_integral_speed link hu reg
  have cg := k.continuousOn_curveSpeed (uniqueDiffOn_Icc hu) reg
  refine (ENNReal.ofReal_le_ofReal bound).trans_eq ?_
  rw [ofReal_integral_eq_lintegral_ofReal (cg.integrableOn_compact isCompact_Icc)
    (ae_of_all _ (k.curveSpeed_nonneg _ _)),pathELength_eq_lintegral_mfderivWithin_Icc]
  exact setLIntegral_congr_fun measurableSet_Icc
    (fun t ht => (k.eNorm_velocity (reg.mdifferentiableOn one_ne_zero t ht)).symm)

theorem chartDistance_le_riemannianEDist (link : Chain.Linked k.step) (x y : X) :
    letI := a.realAtlas
    letI := k.tangentMetric
    ENNReal.ofReal (k.chartDistance x y) ≤ riemannianEDist J x y := by
  let := a.realAtlas
  let := k.tangentMetric
  simp only [riemannianEDist_def,le_iInf_iff]
  intro γ d
  rw [lintegral_norm_mfderiv_Icc_eq_pathELength_projIcc]
  have le := k.chartDistance_le_pathELength link zero_lt_one (d.comp_contMDiffOn contMDiffOn_projIcc)
  change ENNReal.ofReal (k.chartDistance (γ.extend 0) (γ.extend 1)) ≤ _ at le
  rwa [γ.extend_zero,γ.extend_one] at le

end Kahler.ComplexCover.Potential
