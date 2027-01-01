module

public import Kahler.BallPeak
public import Kahler.ChartMass
public import Kahler.MetricBallNorm
public import Kahler.Energy.CoverAubinGreen
public import Kahler.CoverEnergy
import Kahler.LocalDensity

/-! # Pointwise bounds from background mass and moving energy

The high norm is taken on fixed unit balls. The function is centered
against the moving volume, so only one change of measure is needed.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Spatial

/-- Transfer the centered estimate to the background volume. A lower
bound on the log density suffices once the moving Poincaré constant is known. -/
theorem MovingSlice.Poincare.background_of_moving_mean
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {ν : Measure X} {a : MovingSlice ν} {v : X → ℝ} {P B : ℝ}
    (pi : a.Poincare P) (lower : ∀ x, -a.F x ≤ B)
    (hv : a.Admissible v) (mean : (∫ x, v x ∂a.volume) = 0) :
    (∫ x, v x ^ 2 ∂ν) ≤ Real.exp B * P * a.energy v := by
  have cmp := setIntegral_exp_density_le (g := fun x => v x ^ 2)
    a.continuous.neg (exp_density_inv (μ := a.volume) a.continuous rfl)
    MeasurableSet.univ (fun x _ => lower x) (hv.2.1.pow 2) (fun _ _ => sq_nonneg _)
  rw [setIntegral_univ, setIntegral_univ] at cmp
  rw [mul_assoc]
  exact cmp.trans (mul_le_mul_of_nonneg_left (pi.centered hv mean) (Real.exp_pos B).le)

namespace ComplexCover.Potential

variable {κ X : Type*} [Fintype κ] [MetricSpace X] [MeasurableSpace X]
  [BorelSpace X] [CompactSpace X] [Nonempty X]

/-- The constant is fixed before the metric, the representative and the test.
The upper density bound controls the moving Poincaré constant and the lower
one controls the cost of returning to the background. -/
theorem background_sq_of_moving_mean {I : Type*} [Fintype I] [DecidableEq I]
    {a : ComplexCover I κ X} (b : a.Potential) (w : a.Partition)
    (ν : Measure (I → ℂ)) [ν.IsAddHaarMeasure]
    (hp : UniformMovingPoincare (b.energyFamily w ν)) (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : a.Potential} {φ v : X → ℝ}, b.Represents u φ →
      (∀ x, |b.ratio u x| ≤ B) → a.Twice v → (∫ x, v x ∂u.probability ν) = 0 →
      (∫ x, v x ^ 2 ∂b.probability ν) ≤ C * u.dirichlet ν v := by
  obtain ⟨P,hP,pi⟩ := hp.bounded B
  refine ⟨_,mul_nonneg (Real.exp_pos B).le hP,fun {u φ v} rep bound hv mean => ?_⟩
  have vol : (b.energyFamily w ν rep.member).volume = u.probability ν :=
    b.energy_volume w ν rep.member
  have h1 (i) : ContDiffOn ℝ 1 (v ∘ a.e i) (a.e i).source := (hv i).of_le (by norm_num)
  have adm : (b.energyFamily w ν rep.member).Admissible v :=
    ⟨h1,a.continuous_test hv,((u.continuous_length h1).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)⟩
  have sq := (pi rep.member (fun x => (le_abs_self _).trans (bound x))).background_of_moving_mean
    (fun x => (neg_le_abs _).trans (bound x)) adm (vol.symm ▸ mean)
  rw [MovingSlice.energy, vol] at sq
  change _ ≤ Real.exp B * P * ∫ x, u.length v x ^ 2 ∂u.probability ν at sq
  simpa only [length_energy,dirichlet] using sq

variable {n : ℕ} {a : ComplexCover (Fin n) κ X} (b : a.Potential)
  (w : a.Partition) (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]
  (atlas : a.UnitAtlas) (hn : 0 < n)

include atlas hn

/-- Derivatives up to the complex dimension suffice for this fourth-power bound. -/
theorem chart_peak (A : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : X → ℝ, Continuous v → OnBalls (a.localScalar v) →
      ballNorm (a.localScalar v) n ≤ A →
      ∀ x, |v x| ^ 4 ≤ C * ∫ y, v y ^ 2 ∂b.probability ν := by
  obtain ⟨L,hL,mass⟩ := b.chart_mass ν atlas.inside
  refine ⟨_,mul_nonneg (peakCost_nonneg n A) hL,fun v cv smooth bound x => ?_⟩
  obtain ⟨i,z,hz,rfl⟩ := atlas.cover x
  rw [mul_assoc]
  exact smooth.peak_point hn bound
    (fun j y r p hr _ hp sub low => mass v cv j y r p hr hp sub low) i hz

/-- Pointwise control of a moving-mean-zero function by its Dirichlet energy. -/
theorem peak_dirichlet (hp : UniformMovingPoincare (b.energyFamily w ν)) (A B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : a.Potential} {φ v : X → ℝ}, b.Represents u φ →
      (∀ x, |b.ratio u x| ≤ B) → a.Twice v → (∫ x, v x ∂u.probability ν) = 0 →
      OnBalls (a.localScalar v) → ballNorm (a.localScalar v) n ≤ A →
      ∀ x, |v x| ^ 4 ≤ C * u.dirichlet ν v := by
  obtain ⟨L,hL,peak⟩ := b.chart_peak ν atlas hn A
  obtain ⟨P,hP,sq⟩ := b.background_sq_of_moving_mean w ν hp B
  refine ⟨_,mul_nonneg hL hP,fun {_ _ v} rep bound hv mean smooth high x => ?_⟩
  rw [mul_assoc]
  exact (peak v (a.continuous_test hv) smooth high x).trans
    (mul_le_mul_of_nonneg_left (sq rep bound hv mean) hL)

end ComplexCover.Potential
end Kahler
