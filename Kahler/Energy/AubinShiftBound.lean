module

public import Kahler.Energy.CoverAubinCocycleSegment

/-! # Supremum bounds for the Aubin–Mabuchi normalization

The two endpoint measures are probabilities. Their means, and therefore
the energy between them, stay in every interval containing the potential.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential.Represents
open MeasureTheory

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} {b u : a.Potential} {φ : M → ℝ}
  [Fintype κ] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [Nonempty M]
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
  (h : b.Represents u φ) {d B : ℝ}

include w h

theorem aubinMabuchi_sub_le (sup : ∀ x, |φ x - d| ≤ B) :
    |b.aubinMabuchi ν u φ - d| ≤ B := by
  obtain ⟨lo, hi⟩ := h.energy_bounds w ν
  have hiφ (v : a.Potential) : Integrable φ (v.probability ν) :=
    (a.continuous_test h.twice).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [abs_sub_le_iff]
  constructor
  · apply sub_le_iff_le_add.mpr
    refine hi.trans ?_
    simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono (hiφ b) (integrable_const (B + d))
        (fun x => sub_le_iff_le_add.mp (abs_sub_le_iff.mp (sup x)).1)
  · apply sub_le_comm.mpr
    refine le_trans ?_ lo
    simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono (integrable_const (d - B)) (hiφ u)
        (fun x => sub_le_comm.mp (abs_sub_le_iff.mp (sup x)).2)

theorem aubinMabuchi_le_sup (sup : ∀ x, |φ x| ≤ B) :
    |b.aubinMabuchi ν u φ| ≤ B := by
  simpa only [sub_zero] using h.aubinMabuchi_sub_le w ν (d := 0)
    (fun x => by simpa only [sub_zero] using sup x)

theorem aubinMabuchi_shift_bound (zero : b.aubinMabuchi ν u φ = 0)
    (sup : ∀ x, |φ x - d| ≤ B) : |d| ≤ B := by
  simpa only [zero, zero_sub, abs_neg] using h.aubinMabuchi_sub_le w ν sup

end Kahler.ComplexCover.Potential.Represents
