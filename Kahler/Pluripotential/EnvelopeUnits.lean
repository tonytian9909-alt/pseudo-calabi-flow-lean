module

public import Kahler.Pluripotential.EnvelopeDomination
public import Kahler.Pluripotential.ContactRestriction
public import Kahler.UnitTopPower

/-! # Volumes of envelopes in a fixed reference unit

The envelope background k need not represent the class of the
reference b. Only the comparison volume v is assumed to have the
same total mass as b. In particular the mass of k remains visible.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MeasureTheory Set
open scoped ComplexOrder

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [MetricSpace M]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
  {a : ComplexCover ι κ M} (b : a.Potential) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
  {k v : a.Potential} {f : M → ℝ} {C : ℝ}

/-- No mass from the background k enters the domination constant. -/
theorem normalized_envelope_le (solve : k.AffineMA) (hf : a.Twice f) (hC : 0 < C)
    (mass : (b.volume ν).real univ = (v.volume ν).real univ)
    (cap : ∀ x, (a.testForm k.metric f (a.index x) (a.point x)).PosSemidef →
      v.detRatio (a.testForm k.metric f) x ≤ C) :
    b.normalizedMA ν k.metric (k.envelope f) ≤
      ENNReal.ofReal C • (v.probability ν).restrict {x | k.envelope f x = f x} := by
  have h := solve.envelope_volume_le_restrict ν hf hC cap
  rw [normalizedMA, ← v.fromVolumeUnits_volume ν, fromVolumeUnits, fromVolumeUnits,
    referenceMass, mass, referenceMass, Measure.restrict_smul, smul_comm (ENNReal.ofReal C)]
  intro S
  exact mul_le_mul_right (h S) _

/-- The mass ratio for a continuous admissible potential can be
computed with any representative of the background form. -/
theorem normalizedMA_mass {θ : κ → (ι → ℂ) → Matrix ι ι ℂ}
    (solve : k.AffineMA) (eq : ∀ i y, y ∈ (a.e i).source → k.metric i y = θ i y)
    (hf : k.ContinuousPSH f) :
    b.normalizedMA ν k.metric f univ = b.formVolume ν θ univ univ := by
  apply (b.inVolumeUnits_apply_inj ν univ).mp
  rw [normalizedMA, b.inVolumeUnits_fromVolumeUnits,
    ← b.volume_eq_inVolumeUnits_formVolume ν k eq]
  exact (solve.ma_limit ν (fun _ _ _ => rfl) hf).mass

/-- Both translations are free. The volume scales by exactly cⁿ. -/
theorem normalizedMA_affine (solve : k.AffineMA) (hf : k.ContinuousPSH f)
    {c : ℝ} (hc : 0 < c)
    (eq : ∀ i y, y ∈ (a.e i).source → v.metric i y = (c : ℂ) • k.metric i y)
    (s t : ℝ) :
    a.mongeAmpere ν v.metric (fun x => c * (f x - s) - t) =
      ENNReal.ofReal (c ^ Fintype.card ι) • b.inVolumeUnits ν (b.normalizedMA ν k.metric f) := by
  rw [normalizedMA, b.inVolumeUnits_fromVolumeUnits]
  have h := solve.ma_limit ν (θ := k.metric) (fun _ _ _ => rfl) hf
  exact (((h.sub_const s).scale hc eq).sub_const t).mongeAmpere_eq (fun _ _ _ => rfl)

end Kahler.ComplexCover.Potential
