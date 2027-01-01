module

public import Kahler.Dbar.FlatDbar

/-! # Holomorphic approximation on coordinate balls

The spectral compactness argument only needs this unweighted estimate.
The constant precedes the ball, scales quadratically with the radius
in the squared norm, and need not be sharp.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Metric

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Flat L² approximation at all centers and radii for a fixed Haar measure. -/
def BallDbar (ν : Measure (ι → ℂ)) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ {z : ι → ℂ} {R : ℝ}, 0 < R → ∀ {F : (ι → ℂ) → ℂ},
    LocallyLipschitzOn (ball z R) F → IntegrableOn (dbarMass F) (ball z R) ν →
    ∃ g : (ι → ℂ) → ℂ, (∀ y ∈ ball z R, ContDiffAt ℂ 2 g y) ∧
      IntegrableOn (fun y => ‖F y - g y‖^2) (ball z R) ν ∧
      (∫ y in ball z R, ‖F y - g y‖^2 ∂ν) ≤
        C * R^2 * ∫ y in ball z R, dbarMass F y ∂ν

variable {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure]

/-- With the weighted solve already available, the flat quadratic
weight gives the coefficient e times the complex dimension. -/
theorem DbarL2.ballDbar (solve : DbarL2 ν) (hn : 0 < Fintype.card ι) : BallDbar ν := by
  refine ⟨Real.exp 1 * Fintype.card ι, mul_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _), ?_⟩
  intro z R hr F lip int
  rw [mul_assoc (Real.exp 1) (Fintype.card ι : ℝ)]
  exact solve.flat_correction hn hr lip int

end Kahler
