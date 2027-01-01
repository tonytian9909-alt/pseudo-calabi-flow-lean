module

public import Kahler.PullbackMetric
public import Kahler.RealGram
public import Kahler.VolumeScale
import Mathlib.Tactic.Positivity

/-! # Real Riemannian volume and Kähler probability volume

The real density is computed from the two slots of the tangent metric
pulled back by the parametrization. The Gram determinant is taken in
real and imaginary coordinate directions. All charts use the standard
product Lebesgue measure. Arbitrary coordinate Haar units enter only
in the comparison after normalization.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open MatrixCalculus MeasureTheory Set GluedMeasure
open scoped ENNReal

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} (k : a.Potential)
local notation "λ₀" => (MeasureTheory.volume : Measure (ι → ℂ))

def realDensity (i : κ) (y : ι → ℂ) : ℝ :=
  Real.sqrt (realGram (k.pullbackMetric i y)).det

theorem realDensity_eq {i : κ} {y : ι → ℂ} (hi : y ∈ (a.e i).source) :
    k.realDensity i y = 2 ^ Fintype.card ι * k.density i y := by
  rw [realDensity, k.pullbackMetric_eq hi]
  exact sqrt_det_realGram (k.positive _ _ hi)

variable [MeasurableSpace M] [BorelSpace M]

section
variable [Countable κ]

theorem realDensity_agrees :
    Agrees (fun i => (a.e i).target)
      (fun i => chartMeasure λ₀ (a.e i) (k.realDensity i))
      ((2 : ℝ≥0∞) ^ Fintype.card ι • k.volume λ₀) := by
  intro i
  rw [chartMeasure_restrict_target, Measure.restrict_smul, k.volume_chart]
  ext s hs
  rw [_root_.smul_apply, smul_eq_mul, chartMeasure_apply _ _ _ hs, chartMeasure_apply _ _ _ hs,
    ← lintegral_const_mul' _ _ (ENNReal.pow_ne_top (by norm_num))]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (chart_preimage_measurable (a.e i) hs)] with y hy
  rw [k.realDensity_eq hy.1, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow zero_le_two]
  norm_num

/-- The volume specified by the pullback Gram determinants in all charts. -/
def riemannianVolume : Measure M :=
  glue (fun i => (a.e i).open_target.measurableSet) a.covers k.realDensity_agrees.compatible

theorem riemannianVolume_chart (i : κ) :
    k.riemannianVolume.restrict (a.e i).target = chartMeasure λ₀ (a.e i) (k.realDensity i) :=
  (agrees _ _ k.realDensity_agrees.compatible i).trans (chartMeasure_restrict_target _ _ _)

theorem riemannianVolume_eq :
    k.riemannianVolume = (2 : ℝ≥0∞) ^ Fintype.card ι • k.volume λ₀ :=
  (agrees _ _ k.realDensity_agrees.compatible).unique a.covers k.realDensity_agrees

def riemannianProbability : Measure M :=
  ProbabilityTheory.cond k.riemannianVolume univ

end

variable [Fintype κ]

theorem probability_eq_riemannian (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure] :
    k.probability ν = k.riemannianProbability := by
  rw [riemannianProbability, k.riemannianVolume_eq]
  exact k.probability_eq_cond_two_pow ν

instance riemannianProbability_one [CompactSpace M] [Nonempty M] :
    IsProbabilityMeasure k.riemannianProbability := by
  rw [← k.probability_eq_riemannian λ₀]
  infer_instance

end Kahler.ComplexCover.Potential
