module

public import Kahler.Sobolev.SurfaceCentered
public import Kahler.Sobolev.EntropySobolev
public import Kahler.SmoothMovingEstimates

/-! # Moving inequalities from dimension-specific centered estimates

The gain is fixed before the moment exponent, threshold, metric and test.
The smooth moving family suffices for the density argument extending it
to fourth-order local potentials.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential

open MeasureTheory

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [MetricSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
  {a : ComplexCover ι κ X} (b : a.Potential)

/-- The geometric citation is needed only in complex dimension at least two. -/
def SobolevReference : Prop :=
  let n : ℝ := Fintype.card ι
  2 ≤ Fintype.card ι → b.unitWedge.NashSobolevAt (2*n) (nashGain n)

variable {b} [ConnectedSpace X] (w : a.Partition)
  (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

theorem SobolevReference.centered (ref : b.SobolevReference)
    (hb : b.Smooth) (hn : 0 < Fintype.card ι) :
    ∃ χ : ℝ, 1 < χ ∧
      (if Fintype.card ι = 1 then χ = 2 else χ < (Fintype.card ι : ℝ) / (Fintype.card ι - 1 : ℝ)) ∧
      ∀ p B : ℝ, 1 < p → 0 < B → ∃ C : ℝ, 0 ≤ C ∧
        ∀ v, (b.smoothEnergyFamily w ν v).densityMoment p ≤ B →
          (b.smoothEnergyFamily w ν v).CenteredSobolev χ C := by
  by_cases one : Fintype.card ι = 1
  · refine ⟨2, one_lt_two, by simp [one], fun p B hp hB => ?_⟩
    obtain ⟨C,hC,cap⟩ := b.curve_moving one w ν hp hB
    exact ⟨C,hC,fun v => cap v.val⟩
  · have dim : 2 ≤ Fintype.card ι := by omega
    have n : 1 < (Fintype.card ι : ℝ) := by exact_mod_cast (show 1 < Fintype.card ι by omega)
    obtain ⟨hχ,lt,sub⟩ := nashGain_bounds n
    refine ⟨nashGain (Fintype.card ι),hχ,by simpa [one] using sub,fun p B hp hB => ?_⟩
    have hs : (Fintype.card ι : ℝ) < 2 * Fintype.card ι := by linarith
    obtain ⟨C,hC,cap⟩ := (ref dim).moving w ν hb dim hs hχ lt hp hB
    exact ⟨C,hC,fun v => cap v.val v.property⟩

/-- The constants for Poincaré and inhomogeneous Sobolev can be taken
to be C and C+1, respectively, from the very same centered estimate. -/
theorem SobolevReference.estimates (ref : b.SobolevReference)
    (hb : b.Smooth) {n : ℕ} (card : Fintype.card ι = n) (hn : 0 < n) :
    UniformMovingPoincare (b.smoothEnergyFamily w ν) ∧
      UniformMovingSobolev n (b.smoothEnergyFamily w ν) := by
  subst n
  obtain ⟨χ,hχ,sub,cap⟩ := ref.centered w ν hb hn
  exact uniform_moving_of_centered hn hχ sub cap

end Kahler.ComplexCover.Potential
