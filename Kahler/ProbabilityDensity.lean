module

public import Kahler.UnitIntersection
public import Kahler.SmoothStep
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # The density of a normalized top power in arbitrary Kähler classes

The moving volume is divided by its own mass. The reference exterior
power need not have unit mass or share a class with the moving form.
The formula holds at every point for any continuous nonnegative
representative of the Radon–Nikodym derivative.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open MeasureTheory Set
open scoped ENNReal ContDiff

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [MetricSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
  {a : ComplexCover ι κ X} (b u : a.Potential)

/-- Density of ωᵤⁿ/Vᵤ relative to ωᵦⁿ. Only the numerator is normalized. -/
def probabilityDensity (x : X) : ℝ := Real.exp (b.ratio u x) / u.topMass

theorem probabilityDensity_pos (x : X) : 0 < b.probabilityDensity u x :=
  div_pos (Real.exp_pos _) u.topMass_pos

omit [CompactSpace X] [Nonempty X] in
theorem continuous_probabilityDensity : Continuous (b.probabilityDensity u) :=
  (b.continuous_ratio u).rexp.div_const _

omit [CompactSpace X] [Nonempty X] in
theorem smooth_probabilityDensity (hb : b.Smooth) (hu : u.Smooth) :
    a.SmoothScalar (b.probabilityDensity u) :=
  fun i => ((hb.ratio hu) i).exp.div_const _

omit [CompactSpace X] [Nonempty X] in
theorem probabilityDensity_chart {i : κ} {y : ι → ℂ} (hy : y ∈ (a.e i).source) :
    b.probabilityDensity u (a.e i y) =
      (u.metric i y).det.re / (b.metric i y).det.re / u.topMass := by
  rw [probabilityDensity,b.exp_ratio u hy]

theorem log_probabilityDensity (x : X) :
    Real.log (b.probabilityDensity u x) = b.ratio u x - Real.log u.topMass := by
  rw [probabilityDensity, Real.log_div (Real.exp_pos _).ne' u.topMass_pos.ne', Real.log_exp]

theorem wedgeMeasure_ratio :
    a.wedgeMeasure u.metric univ = (a.wedgeMeasure b.metric univ).withDensity
      (fun x => ENNReal.ofReal (Real.exp (b.ratio u x))) := by
  obtain ⟨c,_,_,scale⟩ := a.exists_wedgeScale MeasureTheory.volume
  rw [scale.metric,scale.metric,b.volume_ratio MeasureTheory.volume u,withDensity_smul_measure]

theorem riemannianProbability_density :
    u.riemannianProbability = (a.wedgeMeasure b.metric univ).withDensity
      (fun x => ENNReal.ofReal (b.probabilityDensity u x)) := by
  rw [← u.normalized_wedge, u.wedge_mass, b.wedgeMeasure_ratio u,
    ← withDensity_smul' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr u.topMass_pos).ne')]
  congr 1
  funext x
  rw [Pi.smul_apply, smul_eq_mul, probabilityDensity, div_eq_inv_mul,
    ENNReal.ofReal_mul (inv_nonneg.mpr u.topMass_pos.le), ENNReal.ofReal_inv_of_pos u.topMass_pos]

/-- The measure equation fixes even the values on null sets under
continuity and nonnegativity. -/
theorem riemannianProbability_density_iff {ρ : X → ℝ} (hc : Continuous ρ)
    (hn : ∀ x, 0 ≤ ρ x) :
    u.riemannianProbability = (a.wedgeMeasure b.metric univ).withDensity
      (fun x => ENNReal.ofReal (ρ x)) ↔ ρ = b.probabilityDensity u := by
  refine ⟨fun eq => ?_, by rintro rfl; exact b.riemannianProbability_density u⟩
  have eq' := eq.symm.trans (b.riemannianProbability_density u)
  rw [b.wedge_probability MeasureTheory.volume] at eq'
  let μ := ENNReal.ofReal b.topMass • b.probability MeasureTheory.volume
  let : μ.IsOpenPosMeasure :=
    Measure.isOpenPosMeasure_smul _ (ENNReal.ofReal_pos.mpr b.topMass_pos).ne'
  let : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hd := b.continuous_probabilityDensity u
  have e := (withDensity_eq_iff_of_sigmaFinite (μ := μ)
    hc.measurable.ennreal_ofReal.aemeasurable hd.measurable.ennreal_ofReal.aemeasurable).mp eq'
  refine Measure.eq_of_ae_eq (μ := μ) ?_ hc hd
  filter_upwards [e] with x hx
  exact (ENNReal.ofReal_eq_ofReal_iff (hn x) (b.probabilityDensity_pos u x).le).mp hx

/-- A homothety of the moving metric cancels between the moving
volume form and its total mass. -/
theorem probabilityDensity_of_scaled_metric {k : a.Potential} {c : ℝ} (hc : 0 < c)
    (eq : ∀ i y, y ∈ (a.e i).source → k.metric i y = (c : ℂ) • u.metric i y) :
    b.probabilityDensity k = b.probabilityDensity u := by
  apply (b.riemannianProbability_density_iff u (b.continuous_probabilityDensity k)
    (fun x => (b.probabilityDensity_pos k x).le)).mp
  rw [← b.riemannianProbability_density k,
    ← u.probability_eq_riemannian MeasureTheory.volume,
    ← k.probability_eq_riemannian MeasureTheory.volume]
  exact (probability_scale_metric _ hc eq).symm

variable {b u} {v : X → ℝ}

/-- For two metrics in a common class the moving probability density
over the normalized background is the uncorrected volume ratio.
Normalization is done after selecting the class. -/
theorem Represents.probabilityDensity_unit (h : b.Represents u v)
    (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure] (hn : 0 < Fintype.card ι) :
    b.unitWedge.probabilityDensity u = fun x => Real.exp (b.ratio u x) := by
  symm
  apply (b.unitWedge.riemannianProbability_density_iff u (b.continuous_ratio u).rexp
    (fun x => (Real.exp_pos _).le)).mp
  rw [b.unitWedge.wedgeMeasure_eq_topPower, b.unitWedge_topPower hn,
    ← b.probability_eq_riemannian ν, ← u.probability_eq_riemannian ν]
  exact h.probability_ratio w ν

theorem Represents.log_density_unit (h : b.Represents u v)
    (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure] (hn : 0 < Fintype.card ι) (x : X) :
    b.unitWedge.ratio u x - Real.log u.topMass = b.ratio u x := by
  rw [← b.unitWedge.log_probabilityDensity u, h.probabilityDensity_unit w ν hn, Real.log_exp]

end Kahler.ComplexCover.Potential
