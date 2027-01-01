module

public import Kahler.BallGeometry
public import Kahler.RiemannianDistance
public import Kahler.RicciBound
public import Kahler.SmoothMetric
public import Kahler.RiemannianVolume
public import Kahler.RealDifferential
public import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Rescaling local volume comparison and the L¹ Poincaré inequality

The external input is stated for balls defined using the Riemannian path distance.
The real dimension is twice the complex dimension, and the real
gradient length is √2 times the complex gradient length.
-/
@[expose] public section
namespace Kahler.ComplexCover
open Set MeasureTheory
open scoped ComplexOrder ContDiff Manifold

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι]

namespace Potential

def pathBall [TopologicalSpace X] {a : ComplexCover ι κ X} (k : a.Potential) (z : X) (R : ℝ) :
    Set X := {x | k.pathDistance z x < R}

end Potential

variable [MetricSpace X] [Fintype κ] [MeasurableSpace X] [BorelSpace X]

/-- External input from Saloff-Coste, §5.6.3, Theorems 5.6.4 and 5.6.6
(the p = 1 argument on pp. 177–179). Both inequalities are homogeneous in
the volume measure. The same Poincaré constants work for all metrics,
lower bounds, centers and radii. -/
def RicciBalls (a : ComplexCover ι κ X) [CompactSpace X] : Prop :=
  letI := a.realAtlas
  ConnectedSpace X → 0 < Fintype.card ι →
  ∃ U L : ℝ, 0 < U ∧ 0 < L ∧
  ∀ k : a.Potential, k.MetricRegular ∞ → ∀ K : ℝ, 0 < K → k.RealRicciLower K → ∀ z : X,
    (∀ s R : ℝ, 0 < s → s < R →
      k.riemannianProbability.real (k.pathBall z R) ≤
        (R / s) ^ (2 * Fintype.card ι) *
          Real.exp (Real.sqrt ((2 * (Fintype.card ι : ℝ) - 1) * K) * R) *
          k.riemannianProbability.real (k.pathBall z s)) ∧
    (∀ R : ℝ, 0 < R → ∀ g : X → ℝ, ContMDiff 𝓘(ℝ, ι → ℂ) 𝓘(ℝ) 2 g →
      (∫ x in k.pathBall z R, |g x - (⨍ y in k.pathBall z R, g y ∂k.riemannianProbability)|
        ∂k.riemannianProbability) ≤ U * R * Real.exp (L * Real.sqrt K * R) *
          ∫ x in k.pathBall z (2 * R), k.differentialNorm g x ∂k.riemannianProbability)

private theorem cancel_curvature {r : ℝ} (hr : 0 < r) (C R : ℝ) :
    Real.sqrt (C / r) * (R * Real.sqrt r) = Real.sqrt C * R := by
  rw [Real.sqrt_div' _ hr.le, mul_comm R, ← mul_assoc,
    div_mul_cancel₀ _ (Real.sqrt_pos.mpr hr).ne']

variable [CompactSpace X] {a : ComplexCover ι κ X} {ν : Measure (ι → ℂ)}
  [ν.IsAddHaarMeasure]

/-- At Ricci scale C/r, balls of radius R√r have uniform comparison
and Poincaré constants. Only the latter requires the factor √2. -/
theorem RicciBalls.rescale (ext : a.RicciBalls) (conn : ConnectedSpace X)
    (hn : 0 < Fintype.card ι) {C R : ℝ} (hc : 0 < C) (hR : 1 ≤ R) :
    ∃ K : ℝ, 0 < K ∧ ∀ k : a.Potential, k.Smooth → ∀ r : ℝ, 0 < r →
      k.RicciLower (C/r) → ∀ z, k.BallGeometry ν
        (fun s => {x | k.chartDistance z x / Real.sqrt r < s}) R r K := by
  obtain ⟨U,L,hu,hl,est⟩ := ext conn hn
  have rp : 0 < R := zero_lt_one.trans_le hR
  let V := (7 * R) ^ (2 * Fintype.card ι) *
    Real.exp (Real.sqrt ((2 * (Fintype.card ι : ℝ) - 1) * C) * (7 * R))
  let P := U * R * Real.exp (L * Real.sqrt C * R) * Real.sqrt 2
  have pp : 0 < P := by unfold P; positivity
  refine ⟨max V P,pp.trans_le (le_max_right _ _),?_⟩
  intro k smooth r hr lower z
  have pr := Real.sqrt_pos.mpr hr
  obtain ⟨volume,poincare⟩ := est k smooth.metricRegular (C/r) (div_pos hc hr) lower.intrinsic z
  rw [← k.probability_eq_riemannian ν] at volume poincare
  have ball (s : ℝ) :
      {x | k.chartDistance z x / Real.sqrt r < s} = k.pathBall z (s * Real.sqrt r) := by
    let := conn
    rw [Potential.pathBall,k.pathDistance_eq k.linked]
    exact Set.ext fun _ => div_lt_iff₀ pr
  constructor
  · have lt : Real.sqrt r < 7 * R * Real.sqrt r :=
      lt_mul_of_one_lt_left pr (by linarith only [hR])
    have bound := volume _ _ pr lt
    rw [mul_div_cancel_right₀ _ pr.ne', ← mul_div_assoc, cancel_curvature hr] at bound
    rw [ball,ball,one_mul]
    exact bound.trans (mul_le_mul_of_nonneg_right (le_max_left V P) measureReal_nonneg)
  · intro g hg
    have bound := poincare _ (mul_pos rp pr) g hg.contMDiff
    simp only [k.differentialNorm_eq hg] at bound
    rw [mul_assoc L, cancel_curvature hr, ← mul_assoc L, integral_const_mul] at bound
    rw [ball,ball]
    refine ⟨_,bound.trans ?_⟩
    have leR : 2 * (R * Real.sqrt r) ≤ 3 * R * Real.sqrt r := by
      linarith only [mul_pos rp pr]
    have sub : k.pathBall z (2 * (R * Real.sqrt r)) ⊆ k.pathBall z (3 * R * Real.sqrt r) :=
      fun _ hx => lt_of_lt_of_le hx leR
    have int : Integrable (k.length g) (k.probability ν) :=
      (k.continuous_length (f := g) fun i => (hg i).of_le (by norm_num)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have mono := setIntegral_mono_set int.integrableOn
      (ae_of_all _ (k.length_nonneg g)) (ae_of_all _ sub)
    calc
      _ = P * (Real.sqrt r *
          ∫ x in k.pathBall z (2 * (R * Real.sqrt r)), k.length g x ∂k.probability ν) := by
        unfold P
        ring
      _ ≤ _ := mul_le_mul (le_max_right V P) (mul_le_mul_of_nonneg_left mono pr.le)
        (mul_nonneg pr.le (integral_nonneg (k.length_nonneg g))) (pp.trans_le (le_max_right V P)).le

end Kahler.ComplexCover
