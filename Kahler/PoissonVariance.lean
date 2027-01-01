module

public import Kahler.CoverResolvent
import Kahler.ContinuousPairing
import Kahler.CoverShift
import Mathlib.Tactic.NormNum

/-! # Mean square control by the scalar Laplacian

Only the Poincaré inequality at the given metric is used. The estimate
retains its constant and needs no solvability assumption for Poisson data.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MeasureTheory

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [MetricSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
  {a : ComplexCover ι κ X}

theorem poisson_variance_le (b : a.Potential) (w : a.Partition)
    (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure] {P : ℝ} (hP : 0 ≤ P)
    (pi : (b.energyFamily w ν b.origin).Poincare P) {v : X → ℝ} (hv : a.Twice v) :
    Real.sqrt (∫ x, (v x - ∫ y, v y ∂b.probability ν)^2 ∂b.probability ν) ≤
      P * Real.sqrt (∫ x, (b.laplacian v x)^2 ∂b.probability ν) := by
  let u (x : X) := v x - ∫ y, v y ∂b.probability ν
  have hu : a.Twice u := fun i => (hv i).sub contDiffOn_const
  have reg (i) : ContDiffOn ℝ 1 (u ∘ a.e i) (a.e i).source := (hu i).of_le (by norm_num)
  have adm : (b.energyFamily w ν b.origin).Admissible u :=
    ⟨reg, a.continuous_test hu, ((b.continuous_length reg).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)⟩
  have mean : (∫ x, u x ∂(b.energyFamily w ν b.origin).volume) = 0 := by
    rw [b.origin_volume]
    unfold u
    rw [integral_sub ((a.continuous_test hv).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (integrable_const _)]
    simp
  have bound := pi.centered adm mean
  rw [MovingSlice.energy, b.origin_volume] at bound
  change _ ≤ P * (∫ x, b.length u x ^ 2 ∂b.probability ν) at bound
  rw [b.energy_lap w ν hu] at bound
  have est := poisson_second_moment (μ := b.probability ν) (b.continuous_laplacian hu).neg
    (a.continuous_test hu) (P := P) (by
      simpa only [Pi.neg_apply, neg_mul, mul_comm (b.laplacian u _), integral_neg] using bound) hP
  simpa only [Pi.neg_apply, neg_sq, Real.sqrt_mul (sq_nonneg P), Real.sqrt_sq hP, u,
    b.laplacian_sub_const] using Real.sqrt_le_sqrt est

end Kahler.ComplexCover.Potential
