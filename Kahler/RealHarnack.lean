module

public import Kahler.MetricBallReferences
public import Kahler.Heat.HeatHarnack
public import Kahler.Heat.RiemannianHeat
import Mathlib.Tactic.Ring

/-! # Applying the closed-manifold Li–Yau inequality

Both the moving distance and the divergence generator use the same
metric. The heat input is used only for strictly positive solutions at
positive times. The subsequent removal of the positive offset and the
rescaling of time are independent of this conversion.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover
open Manifold
open scoped ContDiff Manifold

/-- The Li–Yau factor before choosing α. Here m is the real dimension. -/
def liYauFactor (m : ℕ) (α K t₁ t₂ r : ℝ) : ℝ :=
  (t₂/t₁) ^ ((m:ℝ) * α / 2) *
    Real.exp ((m:ℝ) * α / Real.sqrt 2 * (α-1)⁻¹ * K * (t₂-t₁) +
      α * r^2 / (4 * (t₂-t₁)))

theorem liYauFactor_two (m : ℕ) (K t₁ t₂ r : ℝ) :
    liYauFactor m 2 K t₁ t₂ r = harnackFactor m K t₁ t₂ r := by
  unfold liYauFactor harnackFactor
  rw [mul_div_cancel_right₀ _ two_ne_zero, Real.rpow_natCast,
    show (2:ℝ)-1 = 1 by ring, inv_one, mul_one,
    show 2 * r^2 / (4 * (t₂-t₁)) = r^2 / (2 * (t₂-t₁)) by
      rw [show 4 * (t₂-t₁) = 2 * (2 * (t₂-t₁)) by ring,
        mul_div_mul_left _ _ two_ne_zero]]

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X]
  {a : ComplexCover ι κ X}

/-- Li–Yau, Theorem 2.3, pp. 168–169. Only α = 2 on closed manifolds
is used. There is no requirement on the solution at time zero. -/
def Potential.RealHarnackAt [CompactSpace X] [ConnectedSpace X] (k : a.Potential) : Prop :=
  k.MetricRegular ∞ → ∀ K : ℝ, 0 ≤ K → k.RealRicciLower K →
    ∀ u : ℝ → C(X, ℝ), k.DivergenceHeat u → (∀ t : ℝ, 0 < t → ∀ x, 0 < u t x) →
      letI := a.realAtlas
      letI := k.chartMetric
      letI := k.tangentMetric
      IsRiemannianManifold 𝓘(ℝ, ι → ℂ) X →
      ∀ t₁ t₂ : ℝ, 0 < t₁ → t₁ < t₂ → ∀ x y,
        u t₁ x ≤ u t₂ y * liYauFactor (2 * Fintype.card ι) 2 K t₁ t₂ (dist x y)

/-- All metrics are needed for families of auxiliary Kähler metrics.
For one background one may instead give just its fixed instance. -/
def RealHarnack (a : ComplexCover ι κ X) : Prop :=
  ∀ (_ : CompactSpace X) (_ : ConnectedSpace X), 0 < Fintype.card ι →
    ∀ k : a.Potential, k.RealHarnackAt

theorem Potential.RealHarnackAt.liYau [CompactSpace X] [ConnectedSpace X]
    {k : a.Potential} (ref : k.RealHarnackAt) : k.LiYauAt := by
  intro hk K hK lower u heat pos t₁ t₂ ht hlt x y
  have h := ref hk K hK lower u (Potential.divergenceHeat_iff.mpr heat)
    pos k.chartMetric_riemannian t₁ t₂ ht hlt x y
  rw [k.dist_eq_pathDistance, liYauFactor_two, mul_comm] at h
  exact h

theorem RealHarnack.liYau (ref : a.RealHarnack) : a.LiYau :=
  fun comp conn hn k => (ref comp conn hn k).liYau

end Kahler.ComplexCover
