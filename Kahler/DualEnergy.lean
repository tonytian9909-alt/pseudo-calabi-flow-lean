module

public import Kahler.Energy.CoverAubinGreen
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.Linarith

/-! # Variational bounds for the inverse of a scalar Laplacian

Writing the estimate on tests avoids a choice of representative for
the potential of a mean-zero source. The comparison is oriented from
the reference metric k to the metric u.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MeasureTheory

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X]
  [Fintype κ] [MeasurableSpace X] [BorelSpace X] {a : ComplexCover ι κ X}

/-- An upper bound for the supremum of 2⟨f,v⟩ − q(v) over C² tests. -/
def DualBound (k : a.Potential) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
    (μ : Measure X) (f : X → ℝ) (A : ℝ) : Prop :=
  ∀ v, a.Twice v → 2 * (∫ x, f x * v x ∂μ) ≤ k.dirichlet ν v + A

/-- The one-sided quadratic-form version of the inverse comparison.
The source is paired with tests in the same measure on both sides. -/
def GreenComparison (k u : a.Potential) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
    (μ : Measure X) (D : ℝ) : Prop :=
  ∀ f, Continuous f → (∫ x, f x ∂μ) = 0 → ∀ A : ℝ, k.DualBound ν μ f A →
    u.DualBound ν μ f (A + D * ∫ x, f x ^ 2 ∂μ)

variable [Nonempty X] [CompactSpace X] {k : a.Potential}
  {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure] {μ : Measure X} {f v : X → ℝ} {A : ℝ}

theorem DualBound.sq_le (bound : k.DualBound ν μ f A) (w : a.Partition) (hv : a.Twice v) :
    (∫ x, f x * v x ∂μ)^2 ≤ A * k.dirichlet ν v := by
  have quad (t : ℝ) : 0 ≤ k.dirichlet ν v * (t*t) +
      (-2 * ∫ x, f x * v x ∂μ) * t + A := by
    have h : a.Twice (fun x => t * v x) := fun i => contDiffOn_const.mul (hv i)
    have e := bound _ h
    have scale : k.dirichlet ν (fun x => t * v x) = t * (t * k.dirichlet ν v) := by
      rw [← k.pairing_self w ν h, ← k.pairing_self w ν hv]
      have a₁ := k.pairing_linear ν h hv hv t 0
      have a₂ := k.pairing_linear ν hv hv hv t 0
      simp only [zero_mul, add_zero] at a₁ a₂
      rw [a₁, k.pairing_comm w ν h hv, a₂]
    simp only [scale, mul_left_comm (f _) t, integral_const_mul] at e
    linarith only [e]
  have d := discrim_le_zero quad
  unfold discrim at d
  linarith only [d]

end Kahler.ComplexCover.Potential
