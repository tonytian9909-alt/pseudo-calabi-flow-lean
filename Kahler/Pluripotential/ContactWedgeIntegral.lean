module

public import Kahler.Pluripotential.ContactWedge
import Kahler.RelativeDensity
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Positivity

/-! # The signed top power of a C² obstacle on a coincidence set

The chart domain itself may have infinite Lebesgue volume. The determinant
is integrable there because its ratio to a smooth positive density is a
continuous global function. Positivity is only needed after restriction.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MeasureTheory Set ComplexCoordinates ComplexHessian MatrixCalculus
open scoped ComplexOrder Matrix.Norms.Operator ENNReal

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} (b : a.Potential) {f u : M → ℝ}

/-- The determinant can have either sign, including in the transition law. -/
theorem testForm_det_eq (hf : a.Twice f) {i : κ} {y : ι → ℂ} (hy : y ∈ (a.e i).source) :
    (a.testForm b.metric f i y).det.re =
      b.density i y * b.detRatio (a.testForm b.metric f) (a.e i y) := by
  have hj := a.mem (a.e i y)
  change (b.metric i y + a.hessian f i y).det.re = _
  rw [b.metric_add_hessian_transition hf hy hj, det_congruence, Complex.re_ofReal_mul,
    b.density_change hy hj, mul_assoc]
  exact congrArg (_ * ·) (mul_div_cancel₀ _ (b.density_pos _ _ (a.point_mem (a.e i y))).ne').symm

theorem continuousOn_testForm_det (hf : a.Twice f) (i : κ) :
    ContinuousOn (fun y => (a.testForm b.metric f i y).det.re) (a.e i).source := by
  intro y hy
  have cb := contDiff_gram X Y (b.smooth_at hy) (m := 0) (by norm_num)
  have cf := contDiff_gram X Y ((PotentialChart.smooth_complexify (hf i)).contDiffAt
    ((a.e i).open_source.mem_nhds hy)) (m := 0) (by norm_num)
  exact (contDiffAt_det (cb.add cf)).continuousAt.re.continuousWithinAt

/-- No positivity or invertibility of the perturbed matrix is required. -/
theorem continuous_detRatio_testForm (hf : a.Twice f) :
    Continuous (b.detRatio (a.testForm b.metric f)) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  obtain ⟨i,hi⟩ := a.covers x
  apply ((a.e i).continuousAt_iff_continuousAt_comp_right hi).mpr
  have h := (b.continuousOn_testForm_det hf i).div (b.continuous_density i)
    (fun y hy => (b.density_pos i y hy).ne')
  refine (h.congr ?_).continuousAt ((a.e i).open_source.mem_nhds ((a.e i).map_target hi))
  intro y hy
  simp only [Function.comp_apply, Pi.div_apply, b.testForm_det_eq hf hy,
    mul_div_cancel_left₀ _ (b.density_pos i y hy).ne']

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

theorem integrableOn_density [Countable κ] (i : κ) :
    IntegrableOn (b.density i) (a.e i).source ν := by
  have op := (a.e i).open_source.measurableSet
  let := b.volume_finite ν
  have fin := measure_lt_top ((b.volume ν).restrict (a.e i).target) univ
  rw [b.volume_chart, chartMeasure_apply _ _ _ MeasurableSet.univ, preimage_univ, inter_univ] at fin
  refine ⟨(b.continuous_density i).aestronglyMeasurable op,
    (hasFiniteIntegral_iff_ofReal ?_).mpr fin⟩
  filter_upwards [ae_restrict_mem op] with y hy using (b.density_pos i y hy).le

theorem integrableOn_testForm_det [Countable κ] (hf : a.Twice f) (i : κ) :
    IntegrableOn (fun y => (a.testForm b.metric f i y).det.re) (a.e i).source ν := by
  obtain ⟨C,bound⟩ := isCompact_univ.exists_bound_of_continuousOn
    (b.continuous_detRatio_testForm hf).continuousOn
  have op := (a.e i).open_source.measurableSet
  refine Integrable.mono' ((b.integrableOn_density ν i).integrable.mul_const C)
    ((b.continuousOn_testForm_det hf i).aestronglyMeasurable op) ?_
  filter_upwards [ae_restrict_mem op] with y hy
  rw [b.testForm_det_eq hf hy, norm_mul, Real.norm_eq_abs, abs_of_pos (b.density_pos i y hy)]
  exact mul_le_mul_of_nonneg_left (bound _ (mem_univ _)) (b.density_pos i y hy).le

variable {b}
local notation "n" => Fintype.card ι

/-- Integrability of the full real coefficient on the part of the chart
where the obstacle touches. The set S need not be relatively compact. -/
theorem ContinuousPSH.contact_wedge_integrable [Countable κ] (hu : b.ContinuousPSH u)
    (hf : a.Twice f) (le : u ≤ f) (i : κ) {S : Set M} (hS : MeasurableSet S) :
    IntegrableOn (fun y => topWedgeDensity (a.testForm b.metric f i y))
      ((a.e i).source ∩ (a.e i) ⁻¹' (S ∩ {x | u x = f x})) ν := by
  have hd := (b.integrableOn_testForm_det ν hf i).integrable
  have hD := (isClosed_eq hu.continuous (a.continuous_test hf)).measurableSet
  refine (IntegrableOn.mono_set (hd.const_mul ((Nat.factorial n : ℝ) * 2 ^ n))
    inter_subset_left).congr_fun ?_ (chart_preimage_measurable (a.e i) (hS.inter hD))
  intro y hy
  dsimp only
  rw [topWedgeDensity_eq (hu.upperTest.contact_pos hf le i y hy.1 hy.2.2)]

omit [CompactSpace M] [ν.IsAddHaarMeasure] in
theorem ContinuousPSH.contact_wedge_nonneg (hu : b.ContinuousPSH u)
    (hf : a.Twice f) (le : u ≤ f) (i : κ) {S : Set M} (hS : MeasurableSet S) :
    ∀ᵐ y ∂ν.restrict ((a.e i).source ∩ (a.e i) ⁻¹' (S ∩ {x | u x = f x})),
      0 ≤ topWedgeDensity (a.testForm b.metric f i y) := by
  have hD := (isClosed_eq hu.continuous (a.continuous_test hf)).measurableSet
  filter_upwards [ae_restrict_mem (chart_preimage_measurable (a.e i) (hS.inter hD))] with y hy
  have pos := hu.upperTest.contact_pos hf le i y hy.1 hy.2.2
  rw [topWedgeDensity_eq pos]
  exact mul_nonneg (by positivity) (Complex.nonneg_iff.mp pos.det_nonneg).1

variable [Fintype κ]

theorem ContinuousPSH.contact_wedge_apply (hu : b.ContinuousPSH u)
    (hf : a.Twice f) (le : u ≤ f) (i : κ) {S : Set M} (hS : MeasurableSet S) :
    ((a.wedgeMeasure (a.testForm b.metric f) {x | u x = f x}).restrict (a.e i).target) S =
      ENNReal.ofReal (∫ y in (a.e i).source ∩ (a.e i) ⁻¹' (S ∩ {x | u x = f x}),
        topWedgeDensity (a.testForm b.metric f i y)) := by
  have hD := (isClosed_eq hu.continuous (a.continuous_test hf)).measurableSet
  rw [hu.contact_wedge_chart hf le, Measure.restrict_apply hS, chartMeasure_apply _ _ _ (hS.inter hD)]
  exact (ofReal_integral_eq_lintegral_ofReal (hu.contact_wedge_integrable _ hf le i hS)
    (hu.contact_wedge_nonneg _ hf le i hS)).symm

/-- Test each Borel set in every chart with the ordinary real integral.
Finiteness of μ ensures that passing to real masses is reversible. -/
theorem ContinuousPSH.contact_wedge_iff_integral (hu : b.ContinuousPSH u)
    (hf : a.Twice f) (le : u ≤ f) {μ : Measure M} [IsFiniteMeasure μ] :
    μ.restrict {x | u x = f x} = a.wedgeMeasure (a.testForm b.metric f) {x | u x = f x} ↔
    ∀ (i : κ) (S : Set M), MeasurableSet S →
      (μ.restrict {x | u x = f x}).real (S ∩ (a.e i).target) =
        ∫ y in (a.e i).source ∩ (a.e i) ⁻¹' (S ∩ {x | u x = f x}),
          topWedgeDensity (a.testForm b.metric f i y) := by
  rw [Measure.ext_iff_of_iUnion_eq_univ (show (⋃ i, (a.e i).target) = univ from
    eq_univ_of_forall fun x => mem_iUnion.mpr (a.covers x))]
  refine forall_congr' fun i => ?_
  constructor
  · intro eq S hS
    rw [← measureReal_restrict_apply hS, eq, measureReal_def, hu.contact_wedge_apply hf le i hS]
    exact ENNReal.toReal_ofReal (integral_nonneg_of_ae (hu.contact_wedge_nonneg _ hf le i hS))
  · intro h
    ext S hS
    rw [Measure.restrict_apply hS, hu.contact_wedge_apply hf le i hS, ← h S hS,
      measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

end Kahler.ComplexCover.Potential
