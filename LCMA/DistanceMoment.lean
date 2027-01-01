module

public import LCMA.DistanceCriterion
public import Mathlib.Topology.MetricSpace.Lipschitz

/-! # Diagonal distance tests for LCMA resolvents

For an order-preserving linear map fixing constants, the first distance
moment at y is exactly the largest pointwise error on the unit Lipschitz
ball. The optimizer is the distance from y. In particular the two-point
distance test in Proposition 5.9 can be reduced to a single point without
changing its constant.
-/
@[expose] public section
noncomputable section
namespace LCMA
open Kahler Kahler.ComplexCover MeasureTheory
open scoped NNReal

variable {X : Type*} [MetricSpace X]

section PositiveOperator
variable (S : C(X,ℝ) →ₗ[ℝ] C(X,ℝ)) (mono : Monotone S)
  (fixed : ∀ c : ℝ, S (ContinuousMap.const X c) = ContinuousMap.const X c)
include mono fixed

/-- The first moment controls the error at the same point, with no
kernel representation or differentiability assumption. -/
theorem lipschitz_error_le_moment {K : ℝ≥0} {v : C(X,ℝ)}
    (hv : LipschitzWith K v) (y : X) :
    |S v y - v y| ≤ (K : ℝ) * S (distanceTest y) y := by
  let c := ContinuousMap.const X (v y)
  let d := (K : ℝ) • distanceTest y
  have bound (x) : |(v - c) x| ≤ d x := by
    change |v x - v y| ≤ K * dist y x
    rw [dist_comm, ← Real.dist_eq]
    exact hv.dist_le_mul x y
  have low := mono (show -d ≤ v - c from fun x => (abs_le.mp (bound x)).1)
  have high := mono (show v - c ≤ d from fun x => (abs_le.mp (bound x)).2)
  unfold c d at low high
  rw [map_neg,map_smul,map_sub,fixed] at low
  rw [map_sub,fixed,map_smul] at high
  exact abs_le.mpr ⟨low y,high y⟩

/-- The diagonal moment is attained, even on a noncompact space. -/
theorem firstMoment_isGreatest (y : X) :
    IsGreatest {r : ℝ | ∃ v : C(X,ℝ), LipschitzWith 1 v ∧ |S v y - v y| = r}
      (S (distanceTest y) y) := by
  constructor
  · have nonneg : 0 ≤ S (distanceTest y) := by
      simpa only [map_zero] using mono (show 0 ≤ distanceTest y from fun _ => dist_nonneg)
    exact ⟨distanceTest y,LipschitzWith.dist_right y,by
      rw [distanceTest_apply,dist_self,sub_zero]
      exact abs_of_nonneg (nonneg y)⟩
  rintro _ ⟨v,hv,rfl⟩
  simpa only [NNReal.coe_one,one_mul] using lipschitz_error_le_moment S mono fixed hv y

end PositiveOperator

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [CompactSpace X]
  [Nonempty X] {a : ComplexCover ι κ X} {b g : a.Potential} {η C : ℝ}

namespace ChartResolvent

/-- Only the value at the center of the distance test is needed. -/
def MomentRate (P : ChartResolvent b g) (η C : ℝ) : Prop :=
  ∀ t : ℝ, ∀ ht : 0 < t, t ≤ 1 → ∀ y, P.R ht (distanceTest y) y ≤ C * t ^ (η/2)

/-- The unit Lipschitz ball, with no condition on the additive constant. -/
def LipschitzRate (P : ChartResolvent b g) (η C : ℝ) : Prop :=
  ∀ t : ℝ, ∀ ht : 0 < t, t ≤ 1 → ∀ v : C(X,ℝ), LipschitzWith 1 v →
    ∀ y, |P.R ht v y - v y| ≤ C * t ^ (η/2)

variable {P : ChartResolvent b g}

omit [CompactSpace X] [Nonempty X] in
theorem DistanceRate.moment (h : P.DistanceRate η C) : P.MomentRate η C := by
  intro t ht le y
  have cap := h t ht le y y
  rw [dist_self,sub_zero] at cap
  exact (le_abs_self _).trans cap

theorem MomentRate.lipschitz (h : P.MomentRate η C) : P.LipschitzRate η C := by
  intro t ht le v hv y
  exact ((firstMoment_isGreatest (P.R ht).toLinearMap (P.mono ht) (P.const ht) y).2
    ⟨v,hv,rfl⟩).trans (h t ht le y)

omit [CompactSpace X] [Nonempty X] in
theorem LipschitzRate.distance (h : P.LipschitzRate η C) : P.DistanceRate η C :=
  fun t ht le x y => h t ht le (distanceTest x) (LipschitzWith.dist_right x) y

/-- Equality of the admissible constants, including C = 0. -/
theorem distance_iff_moment (P : ChartResolvent b g) :
    P.DistanceRate η C ↔ P.MomentRate η C :=
  ⟨DistanceRate.moment,fun h => h.lipschitz.distance⟩

theorem moment_iff_lipschitz (P : ChartResolvent b g) :
    P.MomentRate η C ↔ P.LipschitzRate η C :=
  ⟨MomentRate.lipschitz,fun h => h.distance.moment⟩

/-- The three distance/Lipschitz tests have the same constant.
Comparison with the trace and general modulus retains exactly the
geometric changes of constants from Proposition 5.9. -/
theorem distanceMomentCriterion {I : Type*} {k : I → a.Potential}
    (base : b.BackgroundDistance) (R : ∀ i, ChartResolvent b (k i)) (he : 0 < η) :
    List.TFAE [
      ∃ C : ℝ, 0 < C ∧ ∀ i, (R i).TraceRate η C,
      ∃ C : ℝ, 0 < C ∧ ∀ i, (R i).ModulusRate η C,
      ∃ C : ℝ, 0 < C ∧ ∀ i, (R i).DistanceRate η C,
      ∃ C : ℝ, 0 < C ∧ ∀ i, (R i).MomentRate η C,
      ∃ C : ℝ, 0 < C ∧ ∀ i, (R i).LipschitzRate η C] := by
  have three := distanceCriterion base R he
  tfae_have 1 ↔ 2 := three.out 1 2
  tfae_have 2 ↔ 3 := three.out 2 3
  tfae_have 3 ↔ 4 := exists_congr fun _ =>
    and_congr_right fun _ => forall_congr' fun i => (R i).distance_iff_moment
  tfae_have 4 ↔ 5 := exists_congr fun _ =>
    and_congr_right fun _ => forall_congr' fun i => (R i).moment_iff_lipschitz
  tfae_finish

end ChartResolvent

/-- Specialization to the continuous representative of each weak
LCMA resolvent on a fixed cohomology class. -/
theorem distanceMomentCriterion [Fintype κ] [MeasurableSpace X] [BorelSpace X]
    (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
    {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {I : Type*} {k : I → b.SameClass}
    (base : b.BackgroundDistance) (p : ∀ i, SlicePoisson (k i) E Y) (he : 0 < η) :
    List.TFAE [
      ∃ C : ℝ, 0 < C ∧ ∀ i, ∀ t : ℝ, ∀ ht : 0 < t, t ≤ 1 → ∀ x,
        |t * continuousResolvent w ν (p i) ht (weightedTrace (k i)) x| ≤ C * t ^ η,
      ∃ C : ℝ, 0 < C ∧ ∀ i, ModulusApproximation w ν (p i) η C,
      ∃ C : ℝ, 0 < C ∧ ∀ i, ∀ t : ℝ, ∀ ht : 0 < t, t ≤ 1 → ∀ x y,
        |continuousResolvent w ν (p i) ht (distanceTest x) y - dist x y| ≤ C * t ^ (η/2),
      ∃ C : ℝ, 0 < C ∧ ∀ i, ∀ t : ℝ, ∀ ht : 0 < t, t ≤ 1 → ∀ y,
        continuousResolvent w ν (p i) ht (distanceTest y) y ≤ C * t ^ (η/2),
      ∃ C : ℝ, 0 < C ∧ ∀ i, ∀ t : ℝ, ∀ ht : 0 < t, t ≤ 1 →
        ∀ v : C(X,ℝ), LipschitzWith 1 v → ∀ y,
          |continuousResolvent w ν (p i) ht v y - v y| ≤ C * t ^ (η/2)] :=
  ChartResolvent.distanceMomentCriterion (k := fun i => (k i).val) base
    (fun i => ChartResolvent.ofSlice w ν (p i)) he

end LCMA
