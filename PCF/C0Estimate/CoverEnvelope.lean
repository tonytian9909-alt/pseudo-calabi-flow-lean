module

public import PCF.C0Estimate.CoverContact
public import Kahler.ExponentialEnergy
import Mathlib.Tactic.Positivity

/-! # Unit-volume normalization for the positive envelope

The power n comes from scaling the Monge–Ampère measure. Testing it
against 1 − c z accounts for the extra factor of c in the energy.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow.CoverModel
open Kahler MeasureTheory Set

variable {H X κ E F : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] [Nonempty X] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ν : Measure (Fin n → ℂ)} [haar : ν.IsAddHaarMeasure]
  {G : PCF.ParabolicTheory.Operator E F} (c : CoverModel H a ν G)

def scaledMeasure := (c.family.b.volume ν).withDensity fun x =>
  ENNReal.ofReal (c.family.b.detRatio c.scaledForm x)
def scaledMean (f : X → ℝ) := ∫ x, f x ∂c.scaledMeasure

theorem mass_pos : 0 < c.envelopeMass := by
  have pos : 0 < (c.A - c.family.b.contactL)^n := pow_pos (sub_pos.mpr c.size.lt) _
  rw [envelopeMass, c.family.b.inVolumeUnits_real]
  exact mul_pos (c.family.b.referenceMass_pos ν)
    (pos.trans_le (Contact.mass_ge (c.theta_lower true) pos))

theorem scale_pos : 0 < c.scale := volumeScale_pos n c.mass_pos

theorem scale_unit : c.scale^n * c.envelopeMass = 1 :=
  volumeScale_unit c.dim c.mass_pos

theorem scaledMeasure_eq : c.scaledMeasure =
    ENNReal.ofReal (c.scale^n) • c.family.b.inVolumeUnits ν (c.theta true) := by
  unfold scaledMeasure
  rw [← c.family.b.inVolumeUnits_formVolume, ← c.family.b.inVolumeUnits_smul]
  apply congrArg (c.family.b.inVolumeUnits ν)
  simpa only [Fintype.card_fin, scaledForm, theta] using!
    c.family.b.formVolume_scale ν (c.backgroundForm true) univ c.scale_pos.le

theorem scaledMean_one :
    c.scaledMean (fun _ => 1) = c.scale^n * c.envelopeMass := by
  rw [scaledMean, c.scaledMeasure_eq, integral_smul_measure,
    ENNReal.toReal_ofReal (pow_pos c.scale_pos n).le, integral_const,
    smul_eq_mul, smul_eq_mul, mul_one]
  rfl

theorem scaled_comparison :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ f, Continuous f → (∀ x, 0 ≤ f x) →
      c.model.mean f ≤ D * c.scaledMean f := by
  have l : 0 < (c.A - c.family.b.contactL)^n := pow_pos (sub_pos.mpr c.size.lt) _
  have p := pow_pos c.scale_pos n
  have q := mul_pos p (c.family.b.referenceMass_pos ν)
  refine ⟨((c.A - c.family.b.contactL)^n)⁻¹ / (c.scale^n * c.family.b.referenceMass ν),
    div_nonneg (inv_nonneg.mpr l.le) q.le, ?_⟩
  intro f cf hf
  rw [c.mean, scaledMean, c.scaledMeasure_eq, integral_smul_measure,
    ENNReal.toReal_ofReal p.le, smul_eq_mul, c.family.b.integral_inVolumeUnits,
    ← mul_assoc (c.scale^n), ← mul_assoc, div_mul_cancel₀ _ q.ne']
  exact Contact.integral_le_inv_mul (c.theta_lower true) l hf
    (cf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

def unitBackground : a.Potential :=
  c.size.scaledBasePotential c.smoothGeometry.background true c.scale_pos

theorem unit_metric :
    ∀ j y, y ∈ (a.e j).source → c.unitBackground.metric j y = c.scaledForm j y :=
  c.size.scaledBasePotential_metric c.smoothGeometry.background true c.scale_pos

def scaledEnergy (u : X → ℝ) :=
  ∫ x, -u x ∂a.mongeAmpere ν c.unitBackground.metric u

namespace Obstacles
variable {c} (d : c.Obstacles)

theorem scaled_admissible (h : H) :
    a.UpperTest c.scaledForm (scaledPotential c.scale (d.z true h)) :=
  ((d.admissible true h).scale c.scale_pos).sub_const 1

/-- Scaling the actual envelope volume costs cⁿ. Both translations
preserve the volume, including for a merely continuous envelope. -/
theorem scaled_MA (h : H) :
    a.mongeAmpere ν c.unitBackground.metric (scaledPotential c.scale (d.z true h)) =
      ENNReal.ofReal (c.scale^n) • c.family.b.inVolumeUnits ν (d.σ true h) := by
  have e := c.family.b.normalizedMA_affine ν (d.solve true) (d.psh true h)
    (v := c.unitBackground) c.scale_pos (fun j y hy => by
      rw [c.unit_metric j y hy, d.metric true j y hy]
      rfl) (d.s true h) 1
  rw [Fintype.card_fin] at e
  exact e

theorem scaled_energy (h : H) :
    c.scaledEnergy (scaledPotential c.scale (d.z true h)) = 1 + c.scale^(n+1) * d.energy h := by
  have mass : c.scale^n * (c.family.b.inVolumeUnits ν (d.σ true h)).real univ = 1 := by
    have eq := c.scale_unit
    rw [envelopeMass, c.family.b.inVolumeUnits_real] at eq
    rw [c.family.b.inVolumeUnits_real, show (d.σ true h).real univ = (c.theta true).real univ
      from congrArg ENNReal.toReal (d.full true h)]
    exact eq
  rw [scaledEnergy, d.scaled_MA]
  exact Contact.scale c.scale_pos.le mass
    ((d.cont true h).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

def normalization : EnvelopeNormalization c.model d.z d.energy where
  psh i := a.UpperTest (c.backgroundForm i)
  admissible := d.admissible
  maximum := d.maximum
  V := c.envelopeMass
  positive := c.mass_pos
  ν := c.scaledMean
  scaledPsh := a.UpperTest c.scaledForm
  E := c.scaledEnergy
  scaled := d.scaled_admissible
  volume := c.scaledMean_one
  comparison := c.scaled_comparison
  scaleEnergy := d.scaled_energy

end Obstacles
end PCF.Flow.CoverModel
