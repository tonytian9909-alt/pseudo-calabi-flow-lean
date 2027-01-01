module

public import PCF.W1pEstimate.Evolution.SmallTest
public import PCF.W1pEstimate.Static.Trace
public import PCF.W1pEstimate.Static.Pressure
import Mathlib.Tactic.Linarith

/-! # From the two elliptic tests to the small-F evolution estimate

The constants are fixed at |F| ≤ 1, before the choice of K. The trace test
and the pressure test use the same measure and squared moving F-gradient.
-/

@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.SmallF
open MeasureTheory Set

/-- Coefficients of the trace test (λ, curvature, n and bounds on the
weight), the pressure test (supremum and error coefficient), the volume
bound V and the error coefficient of the evolution C. -/
structure StaticData (p : ℝ) extends Static.Trace.Parameters p where
  pressure : ℝ
  error : ℝ
  C : ℝ
  hpressure : 0 ≤ pressure
  herror : 0 ≤ error
  hC : 0 ≤ C

variable {p : ℝ}
namespace StaticData
variable (b : StaticData p)

/-- No high moment, evolution time or trajectory enters the constants. -/
def constants : Constants p where
  V := b.V
  A := b.toParameters.traceCost
  D := Static.Pressure.boundedCost p b.pressure b.error
  C := b.C
  hp := b.hp
  volume_pos := b.hV
  trace_nonneg := b.toParameters.traceCost_nonneg
  pressure_nonneg := Static.Pressure.boundedCost_nonneg b.herror
  evolution_nonneg := b.hC

end StaticData

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [CompactSpace X] [BorelSpace X]
variable {b : StaticData p} {s : Slice X}

/-- Spatial data for one slice. The test potential u is the weighted
trace of Lemma 4.1, distinct from the evolving gradient weight. -/
structure SliceTests (b : StaticData p) (s : Slice X) where
  u : X → ℝ
  P : X → ℝ
  volume : s.μ.real univ ≤ b.V
  cu : Continuous u
  hu : ∀ x, 0 ≤ u x
  lo : ∀ x, b.m * u x ≤ s.tr x
  hi : ∀ x, s.tr x ≤ b.M * u x
  cp : Continuous P
  bounded : ∀ x, |P x| ≤ b.pressure
  trace : Static.Trace.Test p b.l b.curvature b.n (Static.Trace.mixed s.μ p u s.tr)
    (Pressure.moment s.μ p u) (Static.Trace.mixed s.μ p u (fun x => s.gradF x ^ 2))
  pressure : Static.Pressure.BoundedTest s.μ p (Static.Pressure.smallWeight b.pressure)
    b.pressure b.error
    (Static.Pressure.weighted (Static.Pressure.smallWeight b.pressure) P
      (fun x => s.gradP x ^ 2))
    (Static.Pressure.weight (Static.Pressure.smallWeight b.pressure) P)
    (fun x => s.gradP x ^ 2) (fun x => 1 + s.tr x) (fun x => s.gradF x ^ 2)

/-- (4.7) and (4.203) from the separate elliptic tests. -/
theorem SliceTests.bounds (h : SliceTests b s) : SliceBounds b.constants s := by
  let := s.finite
  have heq : Pressure.moment s.μ (p+1) (s.gradF ^ 2) = s.raw (2*(p+1)) :=
    Static.Pressure.moment_sq s.gradF_nonneg
  refine ⟨h.volume, ?_, ?_⟩
  · exact b.toParameters.from_test h.volume h.cu s.contTr s.contGradF h.hu s.tr_nonneg
      s.gradF_nonneg h.lo h.hi h.trace
  · have hp := Static.Pressure.of_bounded b.hp b.herror h.cp (s.contGradP.pow 2)
      (continuous_const.add s.contTr) (s.contGradF.pow 2) h.bounded
      (fun _ => sq_nonneg _) (fun x => add_nonneg zero_le_one (s.tr_nonneg x))
      (fun _ => sq_nonneg _) h.pressure
    rw [heq] at hp
    exact hp

/-- Construct the evolution inputs without assuming either elliptic bound. -/
theorem Evolution.of_tests {σ : ℝ → Slice X} {T : ℝ}
    (hc : ContinuousOn (fun t => (σ t).moment b.constants.K p) (Ico 0 T))
    (hs : ∀ t ∈ Ioo 0 T, (∀ x, |(σ t).F x| ≤ 1) → Nonempty (SliceTests b (σ t)))
    (hd : ∀ t ∈ Ioo 0 T, (∀ x, |(σ t).F x| ≤ b.constants.δ) →
      ∃ d, HasDerivAt (fun r => (σ r).moment b.constants.K p) d t ∧
        (σ t).Tested p b.constants.K b.C b.constants.δ d) :
    Evolution b.constants σ T :=
  ⟨hc, fun t ht hf => (hs t ht hf).elim SliceTests.bounds, hd⟩

/-- Use the Bochner and Stokes inputs of (4.149)–(4.163), with K in
place of the small parameter, instead of assuming (4.206) as a whole. -/
theorem Evolution.of_stokes {σ : ℝ → Slice X} {T : ℝ}
    (hc : ContinuousOn (fun t => (σ t).moment b.constants.K p) (Ico 0 T))
    (hs : ∀ t ∈ Ioo 0 T, (∀ x, |(σ t).F x| ≤ 1) → Nonempty (SliceTests b (σ t)))
    (hd : ∀ t ∈ Ioo 0 T, (∀ x, |(σ t).F x| ≤ b.constants.δ) →
      ∃ d, HasDerivAt (fun r => (σ r).moment b.constants.K p) d t ∧
        Nonempty ((σ t).Stokes p b.constants.K b.C b.constants.δ d)) :
    Evolution b.constants σ T := by
  refine Evolution.of_tests hc hs ?_
  intro t ht hf
  obtain ⟨d, hd', ⟨h⟩⟩ := hd t ht hf
  exact ⟨d, hd', h.tested b.hp b.constants.K_pos.le b.hC hf⟩

end PCF.ContinuationEstimates.SmallF
