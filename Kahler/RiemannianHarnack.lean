module

public import Kahler.RealHarnack
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Kahler.AtlasSmooth
public import Kahler.RealModel

/-! # Li–Yau on a closed real manifold

Li–Yau, Acta Math. 156 (1986), Theorem 2.3, pp. 168–169. We use α = 2.
An empty boundary discharges both convexity and the Neumann condition.
The scalar heat solution is only required to be smooth and positive
on the open positive half-line. The factor uses the real dimension.
-/
@[expose] public section
namespace Kahler.ComplexCover
open Manifold
open scoped ContDiff Manifold

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X]
  {a : ComplexCover ι κ X}

namespace Potential

variable [CompactSpace X] [ConnectedSpace X]

/-- Positive classical solutions of the real divergence heat equation.
The distance, Ricci tensor, and generator are taken with respect to k.
All geometric side conditions precede the choice of a solution. -/
def LiYauReferenceAt (k : a.Potential) : Prop :=
  letI := a.realAtlas
  letI := k.chartMetric
  letI := k.tangentMetric
  let m := Module.finrank ℝ (ι → ℂ)
  IsManifold 𝓘(ℝ, ι → ℂ) ∞ X → 𝓘(ℝ, ι → ℂ).boundary X = ∅ →
    0 < m → k.MetricRegular ∞ → IsRiemannianManifold 𝓘(ℝ, ι → ℂ) X → CompleteSpace X →
    ∀ K : ℝ, 0 ≤ K → k.RealRicciLower K →
    ∀ u : ℝ → X → ℝ, k.RawHeat u → (∀ t : ℝ, 0 < t → ∀ x, 0 < u t x) →
    ∀ t₁ t₂ : ℝ, 0 < t₁ → t₁ < t₂ → ∀ x y,
      u t₁ x ≤ u t₂ y * liYauFactor m 2 K t₁ t₂ (dist x y)

theorem LiYauReferenceAt.realHarnackAt {k : a.Potential} (ref : k.LiYauReferenceAt)
    (hn : 0 < Fintype.card ι) : k.RealHarnackAt := by
  intro reg K hK lower u heat pos
  let := a.realAtlas
  let := k.chartMetric
  let := k.tangentMetric
  intro riem
  have dim : 0 < Module.finrank ℝ (ι → ℂ) := by
    rw [real_model_dimension]
    exact Nat.mul_pos (by decide) hn
  have bound := ref a.realAtlas_smooth ModelWithCorners.Boundaryless.boundary_eq_empty
    dim reg riem inferInstance K hK lower (fun t => u t) heat pos
  rw [real_model_dimension] at bound
  exact bound

end Potential

/-- The moving family uses the same positive-solution theorem separately
for each metric, with no prescribed common lower Ricci bound. -/
def LiYauReference (a : ComplexCover ι κ X) : Prop :=
  ∀ (_ : CompactSpace X) (_ : ConnectedSpace X) (k : a.Potential), k.LiYauReferenceAt

theorem LiYauReference.realHarnack (ref : a.LiYauReference) : a.RealHarnack :=
  fun comp conn hn k => (ref comp conn k).realHarnackAt hn

end Kahler.ComplexCover
