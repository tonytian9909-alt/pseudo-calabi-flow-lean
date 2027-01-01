module

public import LCMA.ErrorCriterion
public import Kahler.MarkovModulus
public import Kahler.ChartDistance
import Kahler.SquaredBarrier
import Kahler.DistanceChain

/-! # Continuous data and the background scale t^(η/2)

The proof uses the trace estimate alone, without Poincaré or oscillation
decay for shifted solutions. All barriers are fixed before choosing a
slice. No normalization is required of a continuous input.
-/
@[expose] public section
noncomputable section
namespace LCMA
open Kahler Kahler.ComplexCover MeasureTheory
open scoped ENNReal RealInnerProductSpace

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover ι κ X} {b : a.Potential} {g : b.SameClass} {t : ℝ}
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

local notation "H" => Lp ℝ 2 (b.probability ν)
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  (p : SlicePoisson g E Y) (ht : 0 < t)

local notation "J" => ContinuousMap.toLp 2 (b.probability ν) ℝ

/-- A pointwise formulation of (1.4b) that can also be used at nonzero mean. -/
def ModulusApproximation (p : SlicePoisson g E Y) (η C : ℝ) : Prop :=
  ∀ t : ℝ, ∀ ht : 0 < t, t ≤ 1 → ∀ v : C(X, ℝ), ∀ x,
    |continuousResolvent w ν p ht v x - v x| ≤ C * continuousModulus v (t ^ (η / 2))

variable {I : Type*} {d : Family I X} {s : I → b.SameClass}

/-- Equation (5.12b). Sum of squares of fixed tests replaces a cut-off
squared geodesic distance. -/
theorem UniformTrace.secondMoment (bound : UniformTrace d s)
    (poisson : ∀ i, SlicePoisson (s i) E Y)
    (base : b.BackgroundDistance)
    (density : ∀ i, b.ratio (s i).val = d.F i)
    (trace : ∀ i x, Wedge.trace (b.frame (s i).val x).w = d.trace i x)
    (B : ℝ) (hB : 0 ≤ B) :
    ∃ η C : ℝ, 0 < η ∧ η < 1 ∧ 0 ≤ C ∧
      ∀ i, (∀ x, |d.F i x| ≤ B) → ∀ t : ℝ, ∀ ht : 0 < t, t ≤ 1 →
      ∀ x, continuousResolvent w ν (poisson i) ht (squaredDistance x) x ≤ C * t ^ η := by
  obtain ⟨K, hk, barrier⟩ := base.squared_barrier
  obtain ⟨η, C, he, small, hc, cap⟩ := bound.error w ν poisson density trace B hB
  refine ⟨η, K * C, he, small, mul_nonneg hk hc, ?_⟩
  intro i hi t ht ht₁ x
  obtain ⟨f, center, low, lap⟩ := barrier x
  let v : C(X, ℝ) := ⟨f.val, a.continuous_val f⟩
  have err := cap i hi t ht ht₁ _ _ (TestedLaplacian.classical w ν (s i) f) K hk
    (Filter.Eventually.of_forall fun y => by rw [← trace]; exact lap _ _)
  have near := (essentialError_continuous_iff w ν (poisson i) ht v
    (mul_nonneg hk (mul_nonneg hc (Real.rpow_nonneg ht.le η)))).mp err x
  have order : squaredDistance x ≤ v := low
  refine (continuousResolvent_mono w ν (poisson i) ht order x).trans ?_
  rw [show v x = 0 from center, zero_sub, abs_neg] at near
  rw [mul_assoc]
  exact (le_abs_self _).trans near

/-- Tian–Zheng (1.4b). The two powers in the second moment cancel
exactly at radius t^(η/2). -/
theorem UniformTrace.modulus (bound : UniformTrace d s)
    (poisson : ∀ i, SlicePoisson (s i) E Y)
    (base : b.BackgroundDistance)
    (density : ∀ i, b.ratio (s i).val = d.F i)
    (trace : ∀ i x, Wedge.trace (b.frame (s i).val x).w = d.trace i x)
    (B : ℝ) (hB : 0 ≤ B) :
    ∃ η C : ℝ, 0 < η ∧ η < 1 ∧ 0 < C ∧
      ∀ i, (∀ x, |d.F i x| ≤ B) → ModulusApproximation w ν (poisson i) η C := by
  obtain ⟨η, C, he, small, hc, cap⟩ := bound.secondMoment w ν poisson base density trace B hB
  refine ⟨η, 2 * (1+C), he, small, by positivity, ?_⟩
  intro i hi t ht ht₁ v x
  have hr := Real.rpow_pos_of_pos ht (η / 2)
  have hm := continuousModulus_nonneg v (t ^ (η / 2))
  have osc := base.oscillation hr hm (v := v) (fun _ _ h => le_continuousModulus v h)
  refine (modulus_of_second_moment _ (continuousResolvent_mono w ν (poisson i) ht)
    (continuousResolvent_const w ν (poisson i) ht) v hr osc x).trans ?_
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl ?_) zero_le_two) hm
  rw [← Real.rpow_mul_natCast ht.le, Nat.cast_ofNat, div_mul_cancel₀ _ (by norm_num)]
  exact (div_le_iff₀ (Real.rpow_pos_of_pos ht η)).mpr (cap i hi t ht ht₁ x)

variable {w ν p} in
theorem ModulusApproximation.error {η C : ℝ} (upper : ModulusApproximation w ν p η C)
    (hc : 0 ≤ C) (ht₁ : t ≤ 1) (v : C(X, ℝ)) :
    essentialError w ν p ht (J v) ≤ ENNReal.ofReal (C * continuousModulus v (t ^ (η / 2))) := by
  apply (essentialError_continuous_iff w ν p ht v
    (mul_nonneg hc (continuousModulus_nonneg _ _))).mpr
  intro x
  rw [abs_sub_comm]
  exact upper _ ht ht₁ v x

end LCMA
