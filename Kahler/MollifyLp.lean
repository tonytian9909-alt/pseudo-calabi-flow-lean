module

public import Kahler.MollifyAverage
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Prod

/-! # Strong Lᵖ approximation by normalized smooth bumps

The mollification error is an average of translation errors. A probability
average preserves a common Lᵖ bound by the comparison of L¹ and Lᵖ on the
parameter space and Tonelli's theorem.
-/
@[expose] public section
namespace Kahler.Mollify
open MeasureTheory Metric Filter Function
open scoped ENNReal Topology

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A uniform bound for a family persists under a probability average.
The parameter measure need not be related to the base measure. -/
theorem eLpNorm_average_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} [SFinite μ] {ρ : Measure Y} [IsProbabilityMeasure ρ]
    (hp : p ≠ ∞) {g : X → Y → F} (hg : AEStronglyMeasurable (uncurry g) (μ.prod ρ))
    {C : ℝ≥0∞} (bound : ∀ᵐ y ∂ρ, eLpNorm (fun x => g x y) p μ ≤ C) :
    eLpNorm (fun x => ∫ y, g x y ∂ρ) p μ ≤ C := by
  have h1 : 1 ≤ p := Fact.out
  have h0 := (zero_lt_one.trans_le h1).ne'
  have pos := ENNReal.toReal_pos h0 hp
  erw [← ENNReal.rpow_le_rpow_iff pos, eLpNorm_eq_eLpNorm' h0 hp hg.integral_prod_right',
    ← lintegral_rpow_eNorm_eq_rpow_eLpNorm' pos]
  calc
    _ ≤ ∫⁻ x, ∫⁻ y, ‖g x y‖ₑ ^ p.toReal ∂ρ ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hg.prodMk_left] with x hx
      erw [lintegral_rpow_eNorm_eq_rpow_eLpNorm' pos, ← eLpNorm_eq_eLpNorm' h0 hp hx]
      exact ENNReal.rpow_le_rpow (((eNorm_integral_le_lintegral_eNorm (g x)).trans
        lintegral_eNorm_le_eLpNorm_one).trans (eLpNorm_le_eLpNorm_of_exponent_le h1)) pos.le
    _ = ∫⁻ y, ∫⁻ x, ‖g x y‖ₑ ^ p.toReal ∂μ ∂ρ :=
      lintegral_lintegral_swap (hg.eNorm.pow_const _)
    _ ≤ ∫⁻ _y, C ^ p.toReal ∂ρ := by
      apply lintegral_mono_ae
      filter_upwards [hg.prodMk_right, bound] with y hy h
      erw [lintegral_rpow_eNorm_eq_rpow_eLpNorm' pos, ← eLpNorm_eq_eLpNorm' h0 hp hy]
      exact ENNReal.rpow_le_rpow h pos.le
    _ = C ^ p.toReal := by simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure] {f : E → F}

omit [NormedSpace ℝ F] in
/-- Translation is continuous in Lᵖ for every finite exponent at least one. -/
theorem tendsto_translate_sub (hp : p ≠ ∞) (hf : MemLp f p ν) :
    Tendsto (fun y => eLpNorm (fun x => f (x - y) - f x) p ν) (𝓝 0) (𝓝 0) := by
  let τ : E → C(E, E) := fun y => ⟨fun x => x - y, continuous_id.sub continuous_const⟩
  have cont : Continuous τ :=
    ContinuousMap.continuous_of_continuous_uncurry τ (continuous_snd.sub continuous_fst)
  have mp (y : E) : MeasurePreserving (τ y) ν ν := measurePreserving_sub_right ν y
  have c : Continuous (fun y => Lp.compMeasurePreserving (τ y) (mp y) (hf.toLp f)) :=
    continuous_const.compMeasurePreservingLp cont mp hp
  have h := (c.edist (continuous_const (y := hf.toLp f))).tendsto 0
  simp only [Lp.toLp_compMeasurePreserving, Lp.edist_toLp_toLp] at h
  simpa [τ, Function.comp_def, Pi.sub_def] using h

variable [CompleteSpace F]

/-- It suffices to bound translation errors on the outer kernel ball. -/
theorem eLpNorm_sub_le_of_translate (hp : p ≠ ∞) (hi : LocallyIntegrable f ν)
    (b : ContDiffBump (0 : E)) {C : ℝ≥0∞}
    (bound : ∀ y ∈ closedBall (0 : E) b.rOut, eLpNorm (fun x => f (x - y) - f x) p ν ≤ C) :
    eLpNorm (smooth ν b f - f) p ν ≤ C := by
  let ρ := averageMeasure ν b
  let g (x : E) (y : closedBall (0 : E) b.rOut) := f (x - y.val) - f x
  have eq : smooth ν b f - f = fun x => ∫ y, g x y ∂ρ := by
    ext x
    rw [Pi.sub_apply, smooth_eq_average]
    simp only [g, ρ, integral_sub (integrable_translate ν b hi x) (integrable_const (f x)),
      integral_const, probReal_univ, one_smul]
  rw [eq]
  refine eLpNorm_average_le hp (g := g) ?_ (ae_of_all _ fun y => bound y.val y.property)
  have tr : QuasiMeasurePreserving
      (fun z : E × closedBall (0 : E) b.rOut => z.1 - z.2.val) (ν.prod ρ) ν :=
    QuasiMeasurePreserving.prod_of_left
      (measurable_fst.sub (measurable_subtypeVal.comp measurable_snd)).aemeasurable
      (ae_of_all _ fun y => (measurePreserving_sub_right ν y.val).quasiMeasurePreserving)
  exact (hi.aestronglyMeasurable.comp_quasiMeasurePreserving tr).sub
    hi.aestronglyMeasurable.comp_fst

/-- No regularity of the data or control of the ratio of bump radii is needed. -/
theorem tendsto_eLpNorm_sub (hp : p ≠ ∞) (hf : MemLp f p ν) (hi : Integrable f ν)
    {b : ℕ → ContDiffBump (0 : E)}
    (small : Tendsto (fun n => (b n).rOut) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (smooth ν (b n) f - f) p ν) atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, close⟩ := Metric.eventually_nhds_iff.mp
    (ENNReal.tendsto_nhds_zero.mp (tendsto_translate_sub hp hf) ε hε)
  filter_upwards [small.eventually (gt_mem_nhds hδ)] with n hn
  exact eLpNorm_sub_le_of_translate hp hi.locallyIntegrable (b n)
    fun y hy => close ((mem_closedBall.mp hy).trans_lt hn)

end Kahler.Mollify
