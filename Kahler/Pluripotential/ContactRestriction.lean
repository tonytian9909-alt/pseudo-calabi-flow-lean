module

public import Kahler.MongeAmpere.MongeAmpereEnvelope
public import Kahler.Pluripotential.ContactDensityUnits
public import Kahler.Pluripotential.ContactUnits
public import Kahler.ExponentialEnergy

/-! # The remaining contact-set input for continuous potentials

The external restriction equality is stated in geometric volume units,
on one fixed background. Its identification with the Bedford–Taylor
version is a separate literature obligation. The other three conclusions
of `ContactLaw` follow from the smooth monotone equation.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open Set MeasureTheory

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [MetricSpace M]
  [MeasurableSpace M] [BorelSpace M] {a : ComplexCover ι κ M}
  (b : a.Potential) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
  {θ : κ → (ι → ℂ) → Matrix ι ι ℂ}

/-- Express geometric volumes in units of the fixed reference mass,
including when θ is in a different Kähler class. -/
def normalizedMA (θ : κ → (ι → ℂ) → Matrix ι ι ℂ) (u : M → ℝ) : Measure M :=
  b.fromVolumeUnits ν (a.mongeAmpere ν θ u)

/-- Di Nezza–Trapani, Theorem 1, restricted to continuous psh potentials
below C² obstacles. This does not assert concentration on the contact set. -/
def ContactRestriction : Prop :=
  ∀ f u : M → ℝ, a.Twice f → b.ContinuousPSH u → u ≤ f →
    (a.mongeAmpere ν b.metric u).restrict {x | u x = f x} =
      b.inVolumeUnits ν (b.formVolume ν (a.testForm b.metric f) {x | u x = f x})

/-- Unit-volume exponential energy input in the same measure convention.
The constants precede both the exponent and the choice of potential. -/
def UnitEnergy : Prop :=
  ExponentialEnergy (Fintype.card ι) (fun f => ∫ x, f x ∂b.volume ν) b.ContinuousPSH
    (fun u => ∫ x, -u x ∂a.mongeAmpere ν b.metric u)

/-- Agreement on chart sources suffices even for the total extension
of the operator outside the approximation domain. -/
theorem mongeAmpere_congr {η : κ → (ι → ℂ) → Matrix ι ι ℂ}
    (eq : ∀ i y, y ∈ (a.e i).source → θ i y = η i y) (u : M → ℝ) :
    a.mongeAmpere ν θ u = a.mongeAmpere ν η u := by
  unfold mongeAmpere
  congr 1
  ext μ
  exact exists_congr fun k => and_congr_left fun _ =>
    forall_congr' fun i => forall_congr' fun y => forall_congr' fun hy => by rw [eq i y hy]

variable [CompactSpace M] [Nonempty M]

theorem contactLaw_of_restriction (k : a.Potential) (solve : k.AffineMA)
    (eq : ∀ i y, y ∈ (a.e i).source → k.metric i y = θ i y)
    (res : k.ContactRestriction ν) :
    b.ContactLaw ν θ (b.normalizedMA ν θ) where
  supported f u hf env := by
    have cf := a.continuous_test hf
    have e := ((envelope_iff_of_metric eq).mp env).unique (solve.envelope_greatest cf)
    subst u
    unfold normalizedMA
    rw [b.fromVolumeUnits_restrict]
    exact congrArg (b.fromVolumeUnits ν) (solve.envelope_supported ν eq cf)
  restricted f u hf cu test le := by
    have p := (continuousPSH_iff_of_metric eq).mpr ⟨cu,test⟩
    apply (b.inVolumeUnits_inj ν).mp
    rw [normalizedMA,b.inVolumeUnits_restrict_fromVolumeUnits,
      b.inVolumeUnits_testForm_rebase ν k eq,← mongeAmpere_congr ν eq]
    exact res f u hf p le
  envelope f hf :=
    ⟨_,(envelope_iff_of_metric eq).mpr (solve.envelope_greatest (a.continuous_test hf))⟩
  full u cu test := by
    have p := (continuousPSH_iff_of_metric eq).mpr ⟨cu,test⟩
    apply (b.inVolumeUnits_apply_inj ν univ).mp
    rw [normalizedMA,b.inVolumeUnits_fromVolumeUnits,
      ← b.volume_eq_inVolumeUnits_formVolume ν k eq]
    exact (solve.ma_limit ν eq p).mass

end Kahler.ComplexCover.Potential
