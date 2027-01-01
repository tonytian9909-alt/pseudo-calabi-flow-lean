module

public import PCF.Continuation.PressureModulus
public import PCF.W1pEstimate.CoverFamily
public import PCF.C0Estimate.VolumeComparison
public import Kahler.CoverPressureTrace
public import Kahler.CoverTrace
public import Kahler.CoverPartition
public import Kahler.CoverResolvent
public import Kahler.CoverShift

/-! # The linearized Monge–Ampère equation and pressure on a fixed cover

A single Haar measure fixes both probability volumes. The LCMA estimate
uses the background mean. The pressure has mean zero in the moving metric.
The additive constant and the sign of the input Poisson equation can be
changed before applying the estimate. No evolution is required.
-/
@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.CoverFamily
open Kahler MeasureTheory

variable {M H κ : Type*} [MetricSpace M] {n : ℕ} {a : ComplexCover (Fin n) κ M}
  (c : CoverFamily a H) [MeasurableSpace M] [BorelSpace M] [Fintype κ]
  (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]

/-- A classical solution is chartwise C². No weak or distributional
equation is substituted for the pointwise Laplacian. -/
def laplaceFamily : LCMA.Family H M where
  F := c.F
  trace h x := Wedge.trace (c.frame h x).w
  mean v := ∫ x, v x ∂c.b.probability ν
  solves h v f := a.Twice v ∧ (c.u h).laplacian v = f

theorem solves_iff (h : H) (v f : M → ℝ) :
    (c.laplaceFamily ν).solves h v f ↔
      (∀ i, ContDiffOn ℝ 2 (v ∘ a.e i) (a.e i).source) ∧ (c.u h).laplacian v = f :=
  Iff.rfl

/-- The complex trace in *every* chart equals the real source. -/
theorem solves_iff_chart (h : H) (v f : M → ℝ) :
    (c.laplaceFamily ν).solves h v f ↔ a.Twice v ∧
      ∀ i y, y ∈ (a.e i).source → (c.u h).chartLap v i y = (f (a.e i y) : ℂ) := by
  constructor
  · rintro ⟨hv, rfl⟩
    exact ⟨hv, fun _ _ hy => (c.u h).chartLap_eq hv hy⟩
  · rintro ⟨hv, e⟩
    refine ⟨hv, funext fun x => ?_⟩
    have eq := e _ _ (a.point_mem x)
    rw [a.point_eq] at eq
    exact congrArg Complex.re eq

theorem trace_chart (h : H) {i : κ} {y : Fin n → ℂ} (hy : y ∈ (a.e i).source) :
    ((c.laplaceFamily ν).trace h (a.e i y) : ℂ) =
      (((c.u h).metric i y)⁻¹ * c.b.metric i y).trace :=
  (c.frame h (a.e i y)).value.symm.trans (c.b.frame_T_chart (c.u h) hy)

theorem solves_sub_const (h : H) (v f : M → ℝ) (s : ℝ)
    (hv : (c.laplaceFamily ν).solves h v f) :
    (c.laplaceFamily ν).solves h (fun x => v x - s) f :=
  ⟨fun i => (hv.1 i).sub contDiffOn_const, ((c.u h).laplacian_sub_const s v).trans hv.2⟩

variable [CompactSpace M]

/-- Change of normalized volume, with precisely the density used by LCMA. -/
theorem movingIntegral (h : H) (v : M → ℝ) :
    (∫ x, v x ∂(c.u h).probability ν) =
      (c.laplaceFamily ν).mean (fun x => Real.exp (c.F h x) * v x) := by
  rw [(c.represents h).probability_ratio a.cutoffs ν]
  exact integral_exp_density (c.b.continuous_ratio (c.u h)) v

theorem source_mean_zero (h : H) (v f : M → ℝ) (hv : (c.laplaceFamily ν).solves h v f) :
    (c.laplaceFamily ν).mean (fun x => Real.exp (c.F h x) * f x) = 0 := by
  rw [← c.movingIntegral ν, ← hv.2]
  exact (c.u h).mean_lap a.cutoffs ν hv.1

variable [Nonempty M]

theorem density_mass (h : H) :
    (c.laplaceFamily ν).mean (fun x => Real.exp (c.F h x)) = 1 :=
  (c.represents h).normalized a.cutoffs ν

/-- The Poisson equation fixes the scalar term. This check uses no
choice of the pressure's additive constant. -/
theorem poisson_compatibility (h : H) (v : M → ℝ) (R : ℝ) (hv : a.Twice v)
    (he : ∀ x, (c.u h).laplacian v x = R - (c.frame h x).traceRicci) :
    (∫ x, (c.frame h x).traceRicci ∂(c.u h).probability ν) = R := by
  have e : (fun x => (c.frame h x).traceRicci) = fun x => R - (c.u h).laplacian v x :=
    funext fun x => by rw [he, sub_sub_cancel]
  have hi : Integrable ((c.u h).laplacian v) ((c.u h).probability ν) :=
    ((c.u h).continuous_laplacian hv).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [e, integral_sub (integrable_const R) hi, (c.u h).mean_lap a.cutoffs ν hv]
  simp

/-- The input pressure is normalized in the moving metric. The constant
in the Ricci bound is supplied by the fixed background alone. -/
def pressure (hn : 0 < n) (P : H → M → ℝ) (R : ℝ)
    (hp : ∀ h i, ContDiffOn ℝ 2 (P h ∘ a.e i) (a.e i).source)
    (he : ∀ h x, (c.u h).laplacian (P h) x = R - (c.frame h x).traceRicci)
    (hz : ∀ h, (∫ x, P h x ∂(c.u h).probability ν) = 0) : Flow.Pressure H M where
  toFamily := c.laplaceFamily ν
  P := P
  ric h x := (c.frame h x).traceRicci
  Rbar := R
  n := n
  dimPos := hn
  equation h := ⟨hp h, funext (he h)⟩
  shift := c.solves_sub_const ν
  center := Estimates.integral_center (c.b.probability ν)
  signs h := Estimates.signs_of_weighted_mean_zero (c.b.probability ν)
    (c.b.continuous_ratio (c.u h)) (a.continuous_test (hp h))
    ((c.movingIntegral ν h (P h)).symm.trans (hz h))
  ricBound := by
    obtain ⟨L, hl, hb⟩ := c.b.uniform_traceRicci
    exact ⟨L, hl, fun h => hb (c.u h)⟩
  traceLower h x := by
    simpa only [Fintype.card_fin] using! c.b.frame_trace_lower (c.u h) (by simpa using hn) x

/-- Fix the additive ambiguity of an arbitrary family of Poisson solutions. -/
def centerMoving (Q : H → M → ℝ) (h : H) (x : M) :=
  Q h x - ∫ y, Q h y ∂(c.u h).probability ν

theorem centerMoving_zero (Q : H → M → ℝ) (h : H) :
    (∫ x, c.centerMoving ν Q h x ∂(c.u h).probability ν) = 0 :=
  Estimates.integral_center ((c.u h).probability ν) (Q h)

/-- The choice of the representative may depend on the state. -/
theorem centerMoving_shift (Q : H → M → ℝ) (s : H → ℝ) (hq : ∀ h, Continuous (Q h)) :
    c.centerMoving ν (fun h x => Q h x - s h) = c.centerMoving ν Q := by
  funext h x
  have hi : Integrable (Q h) ((c.u h).probability ν) :=
    (hq h).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold centerMoving
  rw [integral_sub hi (integrable_const (s h))]
  simp

/-- The Poisson solution need not be given with a normalization. -/
def pressureOfSolution (hn : 0 < n) (Q : H → M → ℝ) (R : ℝ)
    (hq : ∀ h, a.Twice (Q h))
    (he : ∀ h x, (c.u h).laplacian (Q h) x = R - (c.frame h x).traceRicci) :
    Flow.Pressure H M :=
  c.pressure ν hn (c.centerMoving ν Q) R
    (fun h i => (hq h i).sub contDiffOn_const)
    (fun h x => by
      unfold centerMoving
      rw [(c.u h).laplacian_sub_const, he])
    (c.centerMoving_zero ν Q)

/-- Chen–Zheng use ΔQ = tr Ric − R and velocity F − Q. Negate first,
then impose the moving mean normalization used by the later flow. -/
def pressureOfOppositeSign (hn : 0 < n) (Q : H → M → ℝ) (R : ℝ)
    (hq : ∀ h, a.Twice (Q h))
    (he : ∀ h x, (c.u h).laplacian (Q h) x = (c.frame h x).traceRicci - R) :
    Flow.Pressure H M :=
  c.pressureOfSolution ν hn (fun h x => -Q h x) R (fun h i => (hq h i).neg) (by
    intro h x
    simpa only [neg_one_mul, zero_mul, add_zero, he, neg_sub] using!
      (c.u h).laplacian_linear (hq h) (hq h) (-1) 0 x)

theorem pressureOfOppositeSign_eq (hn : 0 < n) (Q : H → M → ℝ) (R : ℝ)
    (hq : ∀ h, a.Twice (Q h))
    (he : ∀ h x, (c.u h).laplacian (Q h) x = (c.frame h x).traceRicci - R)
    (h : H) (x : M) :
    (c.pressureOfOppositeSign ν hn Q R hq he).P h x =
      (∫ y, Q h y ∂(c.u h).probability ν) - Q h x := by
  change -Q h x - (∫ y, -Q h y ∂(c.u h).probability ν) = _
  rw [integral_neg, neg_sub_neg]

end PCF.ContinuationEstimates.CoverFamily
