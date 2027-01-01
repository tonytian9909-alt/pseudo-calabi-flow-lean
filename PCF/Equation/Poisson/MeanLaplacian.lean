module

public import PCF.Equation.Poisson.CanonicalFlow

/-! # The background Laplacian with its constant mode restored

The volume average fixes the additive constant. Unlike a point constraint,
this functional is smooth under local translations in the operator norm.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow.CoverChart
open Kahler MeasureTheory Function Set Filter CoverModel.Stable
open scoped ContDiff Topology

variable {H X κ E F : Type*} [MetricSpace X] [CompactSpace X] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ι : E →L[ℝ] F} (c : CoverChart H a ι)
  [MeasurableSpace X] [BorelSpace X] [Nonempty X]
  (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]

/-- The mean is taken at the background, independently of the input. -/
def meanLap : E →L[ℝ] F :=
  c.lap 0 + (ContinuousLinearMap.toSpanSingleton ℝ (ι c.unit)).comp
    (((c.integralAt ν 0).comp c.scalar).comp ι)

theorem meanLap_apply (v : E) :
    c.meanLap ν v = c.lap 0 v + c.integralAt ν 0 (c.scalar (ι v)) • ι c.unit := rfl

variable (sol : c.Solvable ν)
include sol

theorem meanLap_invertible : (c.meanLap ν).IsInvertible := by
  let := c.completeStrong
  let := c.completeWeak
  refine isInvertible_of_rankOne (L := c.lap 0) (p := ((c.integralAt ν 0).comp c.scalar).comp ι)
    (e := c.unit) (c.mean_unit ν c.zero_domain) (c.mean_unit ν c.zero_domain)
    (c.lap_unit c.zero_domain) ?_ (c.integral_lap ν c.zero_domain) (sol _ c.zero_domain)
  intro v hv
  exact c.lap_kernel ν c.zero_domain v 0 (by rw [hv,zero_smul])

variable [CompleteSpace E] [CompleteSpace F]
  (x₀ : X) (sm : c.SmoothGeometry)
  {i : κ} {y : Fin n → ℂ} (t : ChartTranslation (a.e i) y)
local notation "model" => c.flowModel ν x₀ sm sol
local notation "W" => Fin n → ℂ
local notation "A" => act model t
local notation "T" => target model t

/-- The conjugate of the full operator, including its rank-one part. -/
def translatedMeanLap (b : W) : E →L[ℝ] F :=
  (T b).toContinuousLinearMap.comp ((c.meanLap ν).comp (A b).symm.toContinuousLinearMap)

local notation "B" => c.translatedMeanLap ν sol x₀ sm t

theorem smooth_translatedMeanLap : ContDiff ℝ ∞ B := by
  have fields := c.translated_fields ν x₀ sol model (fun _ => rfl) t sm.background
  let z := fun b : W => (b,(0 : E))
  have smooth : ContDiff ℝ ∞ z := contDiff_id.prodMk contDiff_const
  have inside (b : W) : z b ∈ c.transportDomain ν x₀ sol model t := by
    change (A b).symm 0 ∈ c.domain
    rw [map_zero]
    exact c.zero_domain
  have lap := fields.lap.comp_contDiff smooth inside
  have mean := (fields.mean c.ev_unit).comp_contDiff smooth inside
  let k := ContinuousLinearMap.toSpanSingleton ℝ (ι c.unit)
  apply contDiffOn_univ.mp
  refine (lap.add ((contDiff_const (c := k)).clm_comp
    (mean.clm_comp (contDiff_const (c := ι))))).contDiffOn.congr ?_
  intro b _
  ext v
  change T b (c.meanLap ν ((A b).symm v)) =
    T b (c.lap ((A b).symm 0) ((A b).symm v)) +
    c.integralAt ν ((A b).symm 0) (c.scalar ((T b).symm (ι v))) • ι c.unit
  have eq : (T b).symm (ι v) = ι ((A b).symm v) := by
    apply (T b).injective
    rw [ContinuousLinearEquiv.apply_symm_apply, ← compat model t, ContinuousLinearEquiv.apply_symm_apply]
  rw [meanLap_apply, map_add, map_smul, TransportFields.target_one (c := model) (t := t)
    (d := c) (ν := ν) (x₀ := x₀) (sol := sol) c.ev_unit, map_zero, eq]

theorem translatedMeanLap_invertible (b : W) : (B b).IsInvertible := by
  unfold translatedMeanLap
  simp only [ContinuousLinearMap.isInvertible_equiv_comp,
    ContinuousLinearMap.isInvertible_comp_equiv, c.meanLap_invertible ν sol]

end PCF.Flow.CoverChart
