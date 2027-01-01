module

public import Kahler.ChartWedgeUnits
public import Kahler.Pluripotential.ContactUnits
public import Kahler.Sobolev.SobolevVolume

/-! # One top-power normalization for an entire complex cover

The conversion from a chart Haar measure to the unnormalized exterior
power is independent of both the reference metric and the tested form.
Only semipositivity on the set of integration is required.
-/
@[expose] public section
namespace Kahler.ComplexCover
open MeasureTheory Set
open scoped ENNReal ComplexOrder

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [TopologicalSpace M]
  [MeasurableSpace M] [BorelSpace M] {a : ComplexCover ι κ M}
  {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure] {c : ℝ≥0∞}

def WedgeScale (a : ComplexCover ι κ M) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
    (c : ℝ≥0∞) : Prop :=
  ∀ (b : a.Potential) (θ : κ → (ι → ℂ) → Matrix ι ι ℂ) {D : Set M}, MeasurableSet D →
    (∀ i y, y ∈ (a.e i).source → a.e i y ∈ D → (θ i y).PosSemidef) →
    a.wedgeMeasure θ D = c • b.inVolumeUnits ν (b.formVolume ν θ D)

variable [CompactSpace M] [Nonempty M]

theorem WedgeScale.metric (h : a.WedgeScale ν c) (v : a.Potential) :
    a.wedgeMeasure v.metric univ = c • v.volume ν := by
  rw [h v v.metric MeasurableSet.univ (fun i y hy _ => (v.positive i y hy).posSemidef),
    ← v.volume_eq_inVolumeUnits_formVolume ν v (fun _ _ _ => rfl)]

omit [CompactSpace M] [Nonempty M] in
theorem Potential.wedgeMeasure_riemannian (b : a.Potential)
    (θ : κ → (ι → ℂ) → Matrix ι ι ℂ) {D : Set M} (hD : MeasurableSet D)
    (pos : ∀ i y, y ∈ (a.e i).source → a.e i y ∈ D → (θ i y).PosSemidef) :
    a.wedgeMeasure θ D = ((Fintype.card ι).factorial : ℝ≥0∞) •
      (b.riemannianVolume.restrict D).withDensity (fun x => ENNReal.ofReal (b.detRatio θ x)) := by
  rw [b.wedgeMeasure_density θ hD pos, b.riemannianVolume_eq,
    Measure.restrict_smul, withDensity_smul_measure, smul_smul,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow zero_le_two]
  norm_num

theorem exists_wedgeScale (a : ComplexCover ι κ M) (ν : Measure (ι → ℂ))
    [ν.IsAddHaarMeasure] : ∃ c : ℝ≥0∞, 0 < c ∧ c ≠ ∞ ∧ a.WedgeScale ν c := by
  obtain ⟨d,hd,fin,vol⟩ := Potential.exists_common_riemannian_scale a ν
  refine ⟨((Fintype.card ι).factorial : ℝ≥0∞) * d, by positivity,
    ENNReal.mul_ne_top (by simp) fin, ?_⟩
  intro b θ D hD pos
  rw [b.wedgeMeasure_riemannian θ hD pos, vol b, Measure.restrict_smul,
    withDensity_smul_measure, smul_smul, b.inVolumeUnits_formVolume_on]

end Kahler.ComplexCover
