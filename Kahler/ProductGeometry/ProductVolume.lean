module

public import Kahler.ProductGeometry.ProductMetricForm
public import Kahler.RiemannianVolume
public import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-! # Product volume for a scaled horizontal metric and a Euclidean line

The Gram determinant specifies a density on every product chart.
Normalizing the horizontal measure affects the product volume only by
a fixed scalar, with no normalization of the noncompact real factor.
-/
@[expose] public section
noncomputable section
namespace Kahler
open MeasureTheory Set
open scoped ENNReal

section
variable {E M : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  (ν : Measure E) (e : OpenPartialHomeomorph E M) (f : E → ℝ)

theorem chartMeasure_const_mul {c : ℝ} (hc : 0 ≤ c) :
    chartMeasure ν e (fun x => c * f x) = ENNReal.ofReal c • chartMeasure ν e f := by
  ext s hs
  rw [smul_apply, smul_eq_mul, chartMeasure_apply ν e _ hs, chartMeasure_apply ν e _ hs,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr fun x => ENNReal.ofReal_mul hc

/-- Forming a product with a passive parameter commutes with pushing a
chart density forward. Only behavior on the chart source is required. -/
theorem chartMeasure_prod_right [SFinite ν] {T : Type*} [TopologicalSpace T] [MeasurableSpace T]
    (σ : Measure T) [SFinite σ] (hf : ContinuousOn f e.source) :
    (chartMeasure ν e f).prod σ =
      chartMeasure (ν.prod σ) (e.prod (OpenPartialHomeomorph.refl T)) (fun z => f z.1) := by
  have he := e.continuousOn.aemeasurable (μ := ν) e.open_source.measurableSet
  have hd := (hf.aemeasurable (μ := ν) e.open_source.measurableSet).ennreal_ofReal
  have eq := Measure.map_prod_map_of_aemeasurable _ σ
    (he.mono_ac (withDensity_absolutelyContinuous _ (fun x => ENNReal.ofReal (f x))))
    measurable_id.aemeasurable
  rw [Measure.map_id, prod_withDensity_left₀ hd, Measure.restrict_prod_eq_prod_univ] at eq
  exact eq

end

namespace ComplexCover.Potential
open MatrixCalculus

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} (k : a.Potential)
local notation "λ₀" => (MeasureTheory.volume : Measure (ι → ℂ))
local notation "λ₁" => (MeasureTheory.volume : Measure ℝ)

def realProductDensity (l : ℝ) (i : κ) (p : (ι → ℂ) × ℝ) : ℝ :=
  Real.sqrt (productGram (productMetricForm l (k.pullbackMetric i p.1))).det

theorem realProductDensity_eq (l : ℝ) (i : κ) (p : (ι → ℂ) × ℝ) :
    k.realProductDensity l i p = l ^ (2 * Fintype.card ι) * k.realDensity i p.1 :=
  sqrt_det_productGram l _

theorem continuousOn_realDensity (i : κ) : ContinuousOn (k.realDensity i) (a.e i).source :=
  (continuousOn_const.mul (k.continuous_density i)).congr fun _ hy => k.realDensity_eq hy

variable [MeasurableSpace M] [BorelSpace M]

variable [Countable κ]

def productVolume (l : ℝ) : Measure (M × ℝ) :=
  (ENNReal.ofReal (l ^ (2 * Fintype.card ι)) • k.riemannianVolume).prod λ₁

theorem riemannianVolume_finite [CompactSpace M] : IsFiniteMeasure k.riemannianVolume := by
  rw [k.riemannianVolume_eq]
  let := k.volume_finite λ₀
  exact ⟨by
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top (ENNReal.pow_ne_top (by norm_num)).lt_top (measure_lt_top _ _)⟩

/-- A countable atlas suffices for the product formula, even if the
horizontal volume is infinite. -/
theorem riemannianVolume_sfinite : SFinite k.riemannianVolume := by
  let R (i : κ) := (a.e i).target
  have cover : (⋃ i, R i) = univ := eq_univ_iff_forall.mpr fun x => mem_iUnion.mpr (a.covers x)
  have local_sf (i : κ) : SFinite (k.riemannianVolume.restrict (R i)) := by
    rw [show R i = (a.e i).target from rfl, k.riemannianVolume_chart, chartMeasure]
    infer_instance
  have dom := Measure.restrict_iUnion_le (μ := k.riemannianVolume) (s := R)
  rw [cover, Measure.restrict_univ] at dom
  exact sfinite_of_absolutelyContinuous (Measure.absolutelyContinuous_of_le dom)

/-- The restriction to each product chart has exactly the density
computed from the metric in both slots, with standard Lebesgue units. -/
theorem productVolume_chart (l : ℝ) (i : κ) :
    (k.productVolume l).restrict ((a.e i).prod (OpenPartialHomeomorph.refl ℝ)).target =
      chartMeasure (λ₀.prod λ₁) ((a.e i).prod (OpenPartialHomeomorph.refl ℝ))
        (k.realProductDensity l i) := by
  let := k.riemannianVolume_sfinite
  have hl : 0 ≤ l ^ (2 * Fintype.card ι) := by
    rw [pow_mul]
    exact pow_nonneg (sq_nonneg l) _
  change (k.productVolume l).restrict ((a.e i).target ×ˢ univ) = _
  rw [productVolume, Measure.prod_smul_left, Measure.restrict_smul,
    ← Measure.restrict_prod_eq_prod_univ, k.riemannianVolume_chart,
    chartMeasure_prod_right _ _ _ λ₁ (k.continuousOn_realDensity i),
    ← chartMeasure_const_mul _ _ _ hl, funext (k.realProductDensity_eq l i)]

/-- A positive, finite change of units, valid even though the total
volume of the product with the full line is infinite. -/
theorem riemannianProbability_prod [CompactSpace M] [Nonempty M]
    {l : ℝ} (hl : 0 < l) :
    ∃ c : ℝ≥0∞, 0 < c ∧ c ≠ ∞ ∧ k.riemannianProbability.prod λ₁ = c • k.productVolume l := by
  let := k.riemannianVolume_finite
  have hv : k.riemannianVolume univ ≠ 0 := by
    rw [k.riemannianVolume_eq, smul_apply, smul_eq_mul]
    let := k.volume_open_pos λ₀
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (isOpen_univ.measure_ne_zero _ univ_nonempty)
  let d := ENNReal.ofReal (l ^ (2 * Fintype.card ι))
  have hd : d ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hl _)).ne'
  have dt : d ≠ ∞ := ENNReal.ofReal_ne_top
  refine ⟨(k.riemannianVolume univ)⁻¹ * d⁻¹,
    pos_iff_ne_zero.mpr (mul_ne_zero (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
      (ENNReal.inv_ne_zero.mpr dt)),
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hv) (ENNReal.inv_ne_top.mpr hd), ?_⟩
  rw [riemannianProbability, ProbabilityTheory.cond, Measure.restrict_univ,
    productVolume, Measure.prod_smul_left, Measure.prod_smul_left, smul_smul,
    mul_assoc, ENNReal.inv_mul_cancel hd dt, mul_one]

end ComplexCover.Potential
end Kahler
