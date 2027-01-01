module

public import Kahler.UnitStrong
public import PCF.Convergence.AtlasRate
public import PCF.Equation.Poisson.CanonicalLaplacian
public import PCF.Convergence.InteriorDecay

/-! # Exponential convergence in the strong coordinates of the initial data

Use the order-one total error. Its scalar part already controls three
spatial derivatives, so no interpolation or change of exponent is needed.
-/
@[expose] public section
namespace PCF.Flow.CoverChart
open Kahler PCF.Flow.ParabolicTheory

variable {H X κ E F : Type*} [MetricSpace X] [CompactSpace X] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ι : E →L[ℝ] F}
  (c : CoverChart H a ι) (w : a.UnitAtlas) (sm : ∀ h, a.SmoothScalar (c.family.φ h))

/-- The cost of returning to the strong norm depends only on the
coordinates and atlas, before choosing either representative. -/
theorem coord_le_atlasErrors :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ u v, ‖c.coord u - c.coord v‖ ≤
      A * (atlasErrors (c := c.family) w sm).total 1 u v := by
  let := c.completeStrong
  obtain ⟨A,ha,cap⟩ := c.coordinates.norm_le_ballNorm w c.distance.chartBiLip
    c.scalar c.scalar_apply
  refine ⟨A,ha,fun u v => ?_⟩
  have eq (x : X) : c.ev x (ι (c.coord u - c.coord v)) = (c.family.φ u - c.family.φ v) x := by
    rw [map_sub,map_sub,c.potential,c.potential,Pi.sub_apply]
  let err := atlasErrors (c := c.family) w sm
  exact (cap _ (smooth_sub sm u v) eq).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (err.metric_nonneg 1 u v)) ha)

variable {z : ℝ → H} {y : H} {δ s : ℝ}

/-- Preserve both the given decay exponent and the starting time. -/
theorem strong_rate
    (rate : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ s,
      (atlasErrors (c := c.family) w sm).total 1 (z t) y ≤ C * Real.exp (-δ * t)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ≥ s, ‖c.coord (z t) - c.coord y‖ ≤ B * Real.exp (-δ * t) := by
  obtain ⟨A,ha,cap⟩ := c.coord_le_atlasErrors w sm
  obtain ⟨C,hc,bound⟩ := rate
  refine ⟨A * C, mul_nonneg ha hc, fun t ht => ?_⟩
  rw [mul_assoc]
  exact (cap _ _).trans (mul_le_mul_of_nonneg_left (bound t ht) ha)

/-- Keep the strong estimate and every atlas estimate at one common
exponent for all positive waiting times. -/
theorem positive_strong_rate
    (rate : PositiveExponential (atlasErrors (c := c.family) w sm) z y) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, 0 < s →
      (∃ B : ℝ, 0 ≤ B ∧ ∀ t ≥ s, ‖c.coord (z t) - c.coord y‖ ≤ B * Real.exp (-δ * t)) ∧
      (∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ s,
        (atlasErrors (c := c.family) w sm).total k (z t) y ≤ C * Real.exp (-δ * t)) := by
  obtain ⟨δ,hd,cap⟩ := rate
  exact ⟨δ,hd,fun s hs => ⟨c.strong_rate w sm (cap s hs 1), cap s hs⟩⟩

end PCF.Flow.CoverChart
