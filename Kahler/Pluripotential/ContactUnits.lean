module

public import Kahler.Pluripotential.ContactPotential
public import Kahler.ExponentialIntegrability
public import Kahler.VolumeUnits

/-! # Contact backgrounds in geometric volume units

The determinant ratio is relative to the reference metric. Restoring
the reference mass gives the volume of the new metric even when the
two metrics are in different classes. The same Haar normalization is
used throughout.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MeasureTheory Set

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} (b : a.Potential)
  {θ : κ → (ι → ℂ) → Matrix ι ι ℂ}

theorem detRatio_eq_exp (k : a.Potential)
    (eq : ∀ i y, y ∈ (a.e i).source → k.metric i y = θ i y) (x : M) :
    b.detRatio θ x = Real.exp (b.ratio k x) := by
  have h := b.exp_ratio k (a.point_mem x)
  rw [a.point_eq,eq _ _ (a.point_mem x)] at h
  exact h.symm

variable [MeasurableSpace M] [BorelSpace M] (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

theorem volume_eq_withDensity_detRatio [Countable κ] (k : a.Potential)
    (eq : ∀ i y, y ∈ (a.e i).source → k.metric i y = θ i y) :
    k.volume ν = (b.volume ν).withDensity fun x => ENNReal.ofReal (b.detRatio θ x) := by
  simp only [b.detRatio_eq_exp k eq]
  exact b.volume_ratio ν k

variable [Fintype κ] [CompactSpace M] [Nonempty M] {c : ℝ}

/-- Equality of measures, with no cohomology hypothesis on the two metrics. -/
theorem volume_eq_inVolumeUnits_formVolume (k : a.Potential)
    (eq : ∀ i y, y ∈ (a.e i).source → k.metric i y = θ i y) :
    k.volume ν = b.inVolumeUnits ν (b.formVolume ν θ univ) :=
  (b.volume_eq_withDensity_detRatio ν k eq).trans (b.inVolumeUnits_formVolume ν θ).symm

theorem restrict_volume_eq_inVolumeUnits_formVolume (k : a.Potential)
    (eq : ∀ i y, y ∈ (a.e i).source → k.metric i y = θ i y) (D : Set M) :
    (k.volume ν).restrict D = b.inVolumeUnits ν (b.formVolume ν θ D) := by
  rw [b.volume_eq_inVolumeUnits_formVolume ν k eq,inVolumeUnits,inVolumeUnits,
    formVolume,formVolume,Measure.restrict_univ,Measure.restrict_smul,restrict_withDensity']

/-- The volume exponent is the complex dimension, independently of
which metric was used to express the unscaled determinant. -/
theorem volume_eq_scaled_formVolume (k : a.Potential) (hc : 0 ≤ c)
    (eq : ∀ i y, y ∈ (a.e i).source → k.metric i y = (c : ℂ) • θ i y) :
    k.volume ν =
      ENNReal.ofReal (c ^ Fintype.card ι) • b.inVolumeUnits ν (b.formVolume ν θ univ) := by
  rw [b.volume_eq_inVolumeUnits_formVolume ν k (θ := fun i y => (c : ℂ) • θ i y) eq,
    b.formVolume_scale ν θ univ hc,b.inVolumeUnits_smul]

theorem volume_real_eq_scaled_formVolume (k : a.Potential) (hc : 0 ≤ c)
    (eq : ∀ i y, y ∈ (a.e i).source → k.metric i y = (c : ℂ) • θ i y) (D : Set M) :
    (k.volume ν).real D =
      c ^ Fintype.card ι * (b.inVolumeUnits ν (b.formVolume ν θ univ)).real D := by
  rw [b.volume_eq_scaled_formVolume ν k hc eq,measureReal_ennreal_smul_apply,
    ENNReal.toReal_ofReal (pow_nonneg hc _)]

/-- Rescaling by the inverse n-th root uses the mass in volume units. -/
theorem volume_unit_of_volumeScale (k : a.Potential) (hn : 0 < Fintype.card ι)
    (hV : 0 < (b.inVolumeUnits ν (b.formVolume ν θ univ)).real univ)
    (eq : ∀ i y, y ∈ (a.e i).source → k.metric i y =
      (volumeScale (Fintype.card ι) ((b.inVolumeUnits ν (b.formVolume ν θ univ)).real univ) : ℂ) •
        θ i y) :
    (k.volume ν).real univ = 1 :=
  (b.volume_real_eq_scaled_formVolume ν k (volumeScale_pos _ hV).le eq univ).trans
    (volumeScale_unit hn hV)

namespace ContactSize
variable {b} {A R L : ℝ} (h : b.ContactSize A R L)

theorem basePotential_volume (hb : b.Smooth) (sign : Bool) :
    (h.basePotential hb sign).volume ν =
      b.inVolumeUnits ν (b.formVolume ν (b.baseForm A (branch sign)) univ) :=
  b.volume_eq_inVolumeUnits_formVolume ν _ (h.basePotential_metric hb sign)

theorem scaledBasePotential_volume (hb : b.Smooth) (sign : Bool) (hc : 0 < c) :
    (h.scaledBasePotential hb sign hc).volume ν =
      b.inVolumeUnits ν (b.formVolume ν (fun i y => (c : ℂ) • b.baseForm A (branch sign) i y) univ) :=
  b.volume_eq_inVolumeUnits_formVolume ν _ (h.scaledBasePotential_metric hb sign hc)

theorem scaledBasePotential_volume_scale (hb : b.Smooth) (sign : Bool) (hc : 0 < c) :
    (h.scaledBasePotential hb sign hc).volume ν =
      ENNReal.ofReal (c ^ Fintype.card ι) • (h.basePotential hb sign).volume ν := by
  rw [h.basePotential_volume ν hb sign]
  exact b.volume_eq_scaled_formVolume ν _ hc.le (h.scaledBasePotential_metric hb sign hc)

theorem scaledBasePotential_unit (hb : b.Smooth) (sign : Bool) (hc : 0 < c)
    (hunit : c ^ Fintype.card ι *
      (b.inVolumeUnits ν (b.formVolume ν (b.baseForm A (branch sign)) univ)).real univ = 1) :
    ((h.scaledBasePotential hb sign hc).volume ν).real univ = 1 :=
  (b.volume_real_eq_scaled_formVolume ν _ hc.le (h.scaledBasePotential_metric hb sign hc)
    univ).trans hunit

end ContactSize
end Kahler.ComplexCover.Potential
