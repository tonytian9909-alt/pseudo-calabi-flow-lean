module

public import Kahler.PeakMoments
public import Kahler.ScaledWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Dyadic comparison of extremals with a prescribed value

The class of functions is fixed across the scales and exponents.
Closure under fourth powers is only used to pass from an L² extension
to an admissible test at exponent 1/2. See Tian–Zheng (3.9), (3.41),
(3.44) and (3.49).
-/
@[expose] public section
noncomputable section
namespace Kahler
open MeasureTheory

variable {X : Type*} [MeasurableSpace X]

def extremalMass (μ : Measure X) (φ : X → ℝ) (q : X) (j : ℕ) (b : ℝ) (h : X → ℂ) :=
  ∫ x, scaledWeight φ q j b h x ∂μ

def extremalDensity (μ : Measure X) (φ : X → ℝ) (q : X) (j : ℕ) (b : ℝ)
    (h : X → ℂ) (x : X) :=
  scaledWeight φ q j b h x / extremalMass μ φ q j b h

structure WeightedMinimum (μ : Measure X) (φ : X → ℝ) (q : X) (S : Set (X → ℂ))
    (j : ℕ) (b : ℝ) (h : X → ℂ) : Prop where
  mem : h ∈ S
  value : h q = 1
  pos : 0 < extremalMass μ φ q j b h
  least : ∀ g ∈ S, g q = 1 → Integrable (scaledWeight φ q j b g) μ →
    extremalMass μ φ q j b h ≤ extremalMass μ φ q j b g

/-- Extension input after normalization at q. -/
def PointExtension (μ : Measure X) (φ : X → ℝ) (q : X) (S : Set (X → ℂ)) (H : ℝ) :=
  ∀ j : ℕ, ∃ g ∈ S, g q = 1 ∧
    let f (x : X) := ‖g x‖^2 * Real.exp (-(2^j * (φ x - φ q)))
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ H

variable {μ ν : Measure X} {φ : X → ℝ} {q : X} {S : Set (X → ℂ)}
  {j : ℕ} {b : ℝ} {h g : X → ℂ} {H A C D M K L : ℝ}

namespace WeightedMinimum

theorem normalized (r : WeightedMinimum μ φ q S j b h) :
    (∀ x, 0 ≤ extremalDensity μ φ q j b h x) ∧ Integrable (extremalDensity μ φ q j b h) μ ∧
    (∫ x, extremalDensity μ φ q j b h x ∂μ) = 1 ∧
    extremalDensity μ φ q j b h q = 1 / extremalMass μ φ q j b h := by
  have hi : Integrable (scaledWeight φ q j b h) μ := by
    by_contra hn
    exact r.pos.ne' (integral_undef hn)
  refine ⟨fun x => div_nonneg (scaledWeight_nonneg _ _ _ _ _ _) r.pos.le, hi.div_const _,?_,?_⟩
  · unfold extremalDensity
    rw [integral_div]
    exact div_self r.pos.ne'
  · rw [extremalDensity,scaledWeight_pole r.value]

theorem terminal (r : WeightedMinimum μ φ q S j (1/2) h)
    (fourth : ∀ f ∈ S, (fun x => f x ^ 4) ∈ S) (ext : PointExtension μ φ q S H) :
    extremalMass μ φ q j (1/2) h ≤ H := by
  obtain ⟨f,mem,hf,int,cap⟩ := ext j
  refine (r.least _ (fourth f mem) (by simp [hf]) ?_).trans ?_
  · rw [scaledWeight_fourth]
    exact int
  · rw [extremalMass, scaledWeight_fourth]
    exact cap

theorem compare (r : WeightedMinimum μ φ q S j (b/2) h)
    (s : WeightedMinimum μ φ q S (j+1) b g) (int : Integrable
      (fun x => Real.sqrt (extremalDensity μ φ q (j+1) b g x)) μ)
    (cap : (∫ x, Real.sqrt (extremalDensity μ φ q (j+1) b g x) ∂μ)^2 ≤ K) :
    extremalMass μ φ q j (b/2) h ^ 2 ≤ extremalMass μ φ q (j+1) b g * K := by
  obtain ⟨test,eq⟩ := scaledWeight_half (φ := φ) (q := q) (j := j) (b := b) (h := g) s.pos int
  refine (pow_le_pow_left₀ r.pos.le (r.least _ s.mem s.value test) 2).trans ?_
  rw [extremalMass,eq]
  exact mul_le_mul_of_nonneg_left cap s.pos.le

end WeightedMinimum

/-- The geometric inputs needed before applying the backward iteration.
The mean-value bound and moment bounds must refer to the same minimizer. -/
structure PeakFamily (μ ν : Measure X) (d : X → X → ℝ) (φ : X → ℝ)
    (q : X) (U : Set X) (S : Set (X → ℂ)) (D M : ℝ)
    (u : ℕ → ℝ → X → ℂ) : Prop where
  minimum : ∀ j b, 0 < b → b ≤ 1/2 → WeightedMinimum μ φ q S j b (u j b)
  moments : ∀ j b, 0 < b → b ≤ 1/2 → ∃ m,
    PeakMoments μ (extremalDensity μ φ q j b (u j b)) (dyadicDistance d j q) D m
  mean : ∀ j b, 0 < b → b ≤ 1/2 → ∀ y ∈ U,
    dyadicVolume ν d j y * extremalDensity μ φ q j b (u j b) y ≤
      M * ∫ x in {x | dyadicDistance d j y x < 1}, extremalDensity μ φ q j b (u j b) x ∂μ

end Kahler
