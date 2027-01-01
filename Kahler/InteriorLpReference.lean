module

public import Kahler.Parabolic.ParabolicSchauderReference
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Real interior Lᵖ theory on balls

Gilbarg–Trudinger, Elliptic Partial Differential Equations of Second
Order, 2nd ed., Thm. 9.11 (9.35–36), pp. 235–236. We use only
C² tests, continuous principal coefficients and no lower order terms.
The estimate is in moment units. Only the inner domain is a ball.
No compact manifold, inverse, mean constraint or family occurs here.
-/
@[expose] public section
noncomputable section
namespace Kahler.Schauder
open MeasureTheory Set Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def derivativePair (u : E → ℝ) (x : E) : (E →L[ℝ] ℝ) × Hess E :=
  (fderiv ℝ u x, fderiv ℝ (fderiv ℝ u) x)

variable [MeasurableSpace E]

/-- Keep the constant explicit when one estimate is used for a whole family. -/
def InteriorMomentAt (ν : Measure E) (p : ℝ) (U V : Set E)
    (A : E → Hess E →L[ℝ] ℝ) (C : ℝ) : Prop :=
  ∀ u : E → ℝ, (∀ x ∈ closure V, ContDiffAt ℝ 2 u x) →
    (∫ x in U, ‖derivativePair u x‖ ^ p ∂ν) ≤ C *
      ((∫ x in V, |u x| ^ p ∂ν) + ∫ x in V, |A x (fderiv ℝ (fderiv ℝ u) x)| ^ p ∂ν)

def InteriorMoment (ν : Measure E) (p : ℝ) (U V : Set E)
    (A : E → Hess E →L[ℝ] ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ InteriorMomentAt ν p U V A C

variable {d : ℕ} {p : ℝ}
local notation "R" => EuclideanSpace ℝ (Fin d)

/-- Real symmetric matrices in ordinary Euclidean coordinates. -/
def InteriorMatrix (V : Set R) (a : R → Fin d → Fin d → ℝ) : Prop :=
  (∀ x ∈ closure V, ∀ i j, a x i j = a x j i) ∧
  (∀ i j, ContinuousOn (fun x => a x i j) (closure V)) ∧
  (∃ M : ℝ, 0 < M ∧ ∀ x ∈ closure V, ∀ i j, |a x i j| ≤ M) ∧
  (∃ c : ℝ, 0 < c ∧ ∀ x ∈ closure V, ∀ z : R,
    c * ‖z‖^2 ≤ ∑ i, ∑ j, a x i j * z i * z j)

/-- The constant may depend on the entire coefficient field and both
domains, but not on the test. -/
def GilbargTrudinger (d : ℕ) (p : ℝ) : Prop :=
  0 < d → 1 < p → ∀ V : Set (EuclideanSpace ℝ (Fin d)), IsOpen V →
    IsCompact (closure V) → ∀ a, InteriorMatrix V a →
    ∀ x r, 0 < r → closedBall x r ⊆ V →
      InteriorMoment volume p (ball x r) V (fun y => matrixOperator (a y))

end Kahler.Schauder
