module

public import Kahler.MetricBallReferences
public import Kahler.RealModel
public import Kahler.SmoothPoincare
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Kahler.VolumeSupport
import Kahler.CoverPartition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The two ball comparisons on a closed real manifold

Hassannezhad–Kokarev–Polterovich, pp. 819–821. Relative volume (2.4)
and the smooth two-point estimate in the proof of Proposition 2.2 use
the same Ricci parameter. We specialize to Ω = M and p = 1.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Set

namespace ComplexCover
open Manifold
open scoped ContDiff Manifold ENNReal

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X]
  {a : ComplexCover ι κ X}
local notation "J" => 𝓘(ℝ, ι → ℂ)

variable [CompactSpace X] [Fintype κ] [MeasurableSpace X] [BorelSpace X]

/-- For Ric ≥ −(m−1)κ g both inequalities use the actual Riemannian volume
and distance. Only the second inequality uses a doubled ball. -/
def BallReference (a : ComplexCover ι κ X) : Prop :=
  letI := a.realAtlas
  let m := Module.finrank ℝ (ι → ℂ)
  ∀ (_ : ConnectedSpace X), IsManifold J ∞ X → (J).boundary X = ∅ → 2 ≤ m →
  ∀ k : a.Potential, k.MetricRegular ∞ →
    letI := k.chartMetric
    letI := k.tangentMetric
    IsRiemannianManifold J X → CompleteSpace X →
    ∀ c : ℝ, 0 < c → k.RealRicciLower (((m : ℝ) - 1) * c) → ∀ z : X,
    (∀ s R : ℝ, 0 < s → s < R →
      k.riemannianVolume.real (Metric.ball z R) ≤
        (R / s) ^ m * Real.exp (((m : ℝ) - 1) * R * Real.sqrt c) *
          k.riemannianVolume.real (Metric.ball z s)) ∧
    (∀ R : ℝ, 0 < R →
      ∀ g : X → ℝ, ContMDiff J 𝓘(ℝ) ∞ g →
        (∫ x in Metric.ball z R, ∫ y in Metric.ball z R, |g x - g y| ∂k.riemannianVolume
          ∂k.riemannianVolume) ≤
        2 ^ (m+1) * Real.exp (((m : ℝ) - 1) * R * Real.sqrt c) *
          R * k.riemannianVolume.real (Metric.ball z R) *
          ∫ x in Metric.ball z (2 * R), k.differentialNorm g x ∂k.riemannianVolume)

/-- Match the two curvature parameters. The factor in the exponent
of the oscillation estimate is exactly the one in relative volume. -/
theorem ball_curvature_exponent {m K : ℝ} (hm : 1 < m) (Kpos : 0 < K) (R : ℝ) :
    (m - 1) * R * Real.sqrt (K / (m - 1)) = Real.sqrt (m - 1) * Real.sqrt K * R := by
  have p := sub_pos.mpr hm
  rw [Real.sqrt_div Kpos.le, mul_comm (m-1), mul_assoc, mul_comm R]
  congr 1
  field_simp
  rw [Real.sq_sqrt p.le]

theorem BallReference.saloffCoste (ref : a.BallReference) : a.SaloffCoste := by
  let := a.realAtlas
  intro conn hn
  let m := Module.finrank ℝ (ι → ℂ)
  have dim : 2 ≤ m := by
    rw [show m = 2 * Fintype.card ι from real_model_dimension ι]
    omega
  have hm : 1 < (m : ℝ) := by exact_mod_cast (show 1 < m from dim)
  have pos := sub_pos.mpr hm
  refine ⟨2 ^ (m+1), Real.sqrt (m - 1), by positivity, Real.sqrt_pos.mpr pos, ?_⟩
  intro k smooth
  let := k.chartMetric
  let := k.tangentMetric
  intro riem complete K hk lower z
  have real : k.RealRicciLower (((m : ℝ) - 1) * (K / (m - 1))) := by
    rwa [mul_div_cancel₀ _ pos.ne']
  obtain ⟨vol,pair⟩ := ref conn a.realAtlas_smooth
    ModelWithCorners.Boundaryless.boundary_eq_empty dim k smooth riem complete
    _ (div_pos hk pos) real z
  constructor
  · intro s R hs hsr
    have v := vol s R hs hsr
    rw [ball_curvature_exponent hm hk R, ← Real.sqrt_mul pos.le] at v
    simp only [m,real_model_dimension,Nat.cast_mul,Nat.cast_ofNat] at v
    exact v
  intro R hr g hg
  have h := pair R hr
  let := k.riemannianVolume_finite
  have hd := k.riemannianVolume_pos_of_open (S := Metric.ball z R)
    Metric.isOpen_ball (Metric.nonempty_ball.mpr hr)
  have test : a.Twice g :=
    fun i => contMDiffOn_iff_contDiffOn.mp
      (hg.comp_contMDiffOn ((a.contMDiffOn_param_smooth i).of_le (by simp)))
  refine k.poincare_of_smooth hd (by positivity) (fun f hf => ?_) test
  have int : Integrable f k.riemannianVolume :=
    (a.continuous_test (v := f) fun i => (hf i).of_le (by simp)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine setIntegral_poincare_of_pair hd int.integrableOn
    ((h f (contMDiff_of_charts hf)).trans_eq ?_)
  rw [ball_curvature_exponent hm hk R]
  ring
end ComplexCover
end Kahler
