module

public import Kahler.Pluripotential.ContactRestriction
import Kahler.Pluripotential.ContactDensity
import Kahler.Pluripotential.ContactMeasure

/-! # Contact identities and exponential bounds in geometric volume units

The reference background b and the contact background k need not
belong to the same class. The determinant ratio compares their volumes
only after restoring the mass used to normalize the reference measure.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MeasureTheory Set

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [MetricSpace M] [CompactSpace M] [Nonempty M] [MeasurableSpace M] [BorelSpace M]
  {a : ComplexCover ι κ M}

/-- Recover the restriction formula in the contact class, without using
the support assertion for envelopes or solving an equation on k. -/
theorem ContactIdentity.contactRestriction {b k : a.Potential}
    {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure]
    {θ : κ → (ι → ℂ) → Matrix ι ι ℂ}
    (h : b.ContactIdentity ν θ (b.normalizedMA ν θ))
    (eq : ∀ i y, y ∈ (a.e i).source → k.metric i y = θ i y) :
    k.ContactRestriction ν := by
  intro f u hf hu le
  obtain ⟨cu,test⟩ := (continuousPSH_iff_of_metric eq).mp hu
  have res := congrArg (b.inVolumeUnits ν) (h.restricted f u hf cu test le)
  rwa [normalizedMA,b.inVolumeUnits_restrict_fromVolumeUnits,
    b.inVolumeUnits_testForm_rebase ν k eq,← mongeAmpere_congr ν eq] at res

/-- An upper density bound preserves the exponent and multiplies the
integral constant by the reference mass times D. -/
theorem alpha_of_detRatio_le (b k : a.Potential)
    (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
    {θ : κ → (ι → ℂ) → Matrix ι ι ℂ}
    (eq : ∀ i y, y ∈ (a.e i).source → k.metric i y = θ i y)
    {D : ℝ} (hd : 0 < D) (upper : ∀ x, b.detRatio θ x ≤ D)
    (h : AlphaInvariant (fun f => ∫ x, f x ∂b.probability ν) (a.UpperTest θ)) :
    AlphaInvariant (fun f => ∫ x, f x ∂k.volume ν) k.ContinuousPSH := by
  obtain ⟨ε,C,hε,hC,est⟩ := h
  have pos := b.referenceMass_pos ν
  have dom := Contact.withDensity_restrict_le (b.probability ν) MeasurableSet.univ
    (f := b.detRatio θ) (fun x _ => upper x)
  refine ⟨ε,b.referenceMass ν * (D * C),hε,mul_pos pos (mul_pos hd hC),?_⟩
  intro u hu cu top
  simp only [b.volume_eq_inVolumeUnits_formVolume ν k eq,b.integral_inVolumeUnits]
  have test := ((continuousPSH_iff_of_metric eq).mp hu).2
  have cont : Continuous (fun x => Real.exp (-ε * u x)) := (continuous_const.mul cu).rexp
  apply mul_le_mul_of_nonneg_left _ pos.le
  exact (Contact.integral_le hd.le dom (fun _ => (Real.exp_pos _).le)
    (cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).trans
    (mul_le_mul_of_nonneg_left (est u test cu top) hd.le)

end Kahler.ComplexCover.Potential
