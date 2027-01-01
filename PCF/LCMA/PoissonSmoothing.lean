module

public import PCF.LCMA.ShiftedCover
public import Kahler.PoissonTest
import Kahler.TestDensity
import Kahler.ProjectedPoisson
import Mathlib.Tactic.NormNum

/-! # Smoothing for classical Poisson data at unit scale

Write −L y = f as (I − L)y = y + f. This uses only the oscillation
estimate at scale one and no smoothness norms of the datum.
-/
@[expose] public section
noncomputable section
namespace PCF.LCMA
open Kahler Kahler.ComplexCover MeasureTheory
open scoped ENNReal RealInnerProductSpace

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover ι κ X} {b : a.Potential} {g : b.SameClass} {t : ℝ}
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]


omit [Nonempty X] in
include w in
theorem slicePoisson_tests {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (p : SlicePoisson g E Y) :
    b.PoissonTests g.val ν := by
  obtain ⟨φ,rep⟩ := g.property
  intro f zero
  have hf : a.Twice f.val := fun i => (f.property i).of_le (by norm_num)
  obtain ⟨v,hv,eq⟩ := p.poisson w ν rep hf zero
  exact ⟨⟨v,hv⟩,eq⟩

/-- The input bound concerns only the magnitude of the source. -/
def PoissonHolder (g : b.SameClass) (α D : ℝ) : Prop :=
  ∀ (f : a.Test4) (y : a.Test), (∫ x, f.val x ∂b.probability ν) = 0 →
    (∫ x, y.val x ∂b.probability ν) = 0 →
    (∀ x, -(Real.exp (b.ratio g.val x) * g.val.laplacian y.val x) = f.val x) →
    ∀ K : ℝ, 0 ≤ K → (∀ x, |f.val x| ≤ K) →
      (∀ x, |y.val x| ≤ D * K) ∧ HolderBound α (D * K) y.val

theorem UniformDecay.poissonHolder {A : Type*} {d : Family A X} {s : A → b.SameClass}
    (dec : UniformDecay d s) (hp : UniformMovingPoincare (b.energyFamily w ν))
    (density : ∀ i, b.ratio (s i).val = d.F i) (B : ℝ) (hB : 0 ≤ B) :
    ∃ α D : ℝ, 0 < α ∧ α < 1 ∧ 0 ≤ D ∧
      ∀ i, (∀ x, |d.F i x| ≤ B) → PoissonHolder ν (s i) α D := by
  obtain ⟨params,drop⟩ := dec B hB
  obtain ⟨P,hP,test⟩ := tested_of_moving hp B
  let scales := measuredScales (b.probability ν) {params with P, P_nn := hP}
  obtain ⟨α,D,ha,ha₁,hD,smooth⟩ := scales.smoothing (X := X)
  refine ⟨α,D,ha,ha₁,hD,?_⟩
  intro i hi f y hf hy eq K hK bound
  let u := y.val + f.val
  have reg : a.Twice u := fun j => (y.property j).add ((f.property j).of_le (by norm_num))
  have zero : (∫ x, u x ∂b.probability ν) = 0 := by
    have cy : Continuous y.val := a.continuous_val y
    simp only [u, Pi.add_apply]
    rw [integral_add (cy.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ((a.continuous_test4 f).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
      hy,hf,add_zero]
  have app : Approx (s i) 1 u y.val := by
    intro x
    rw [one_mul, sub_eq_add_neg, eq]
    rfl
  have test1 := test params (s i) (by
    change ∀ x, |b.ratio (s i).val x| ≤ B
    rwa [density]) 1 u y.val (app.test w ν zero_lt_one (a.continuous_test reg) zero y.property)
      (drop i hi 1 zero_lt_one le_rfl u y.val reg y.property app)
  apply smooth y.val K hK
  have bound1 (x : X) : |u x - y.val x| ≤ K := by simpa [u] using bound x
  simpa only [inv_one,one_mul] using test1.scaleBounds (b.probability ν) zero_lt_one hK bound1

end PCF.LCMA
