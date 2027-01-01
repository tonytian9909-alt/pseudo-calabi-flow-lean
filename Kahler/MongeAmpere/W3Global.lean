module

public import Kahler.Covariant.CovariantOfCharts
public import Kahler.MongeAmpere.RechartW3
public import Kahler.RechartCovariant
import Mathlib.Tactic.Positivity

/-! # Chen–He §4, (4.2), in one fixed background

Only the smooth normalized case on the original manifold is invoked.
The W³ᵠ bound has no chart, shrinking, or solution as an index. For the
application in a different cover, transport the data back and the
covariant norm forward before selecting any coordinate bounds.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MeasureTheory Set

variable {n : ℕ} {κ X J : Type*} [Fintype κ] [MetricSpace X] [MeasurableSpace X]
  [BorelSpace X] {a : ComplexCover (Fin n) κ X} {b : a.Potential}
  {q K : ℝ} {φ : X → ℝ}

/-- Chen–He, arXiv:1004.0543v2, p. 14, (4.2), with the constant
approximation sequence. Both norms use the background real metric. -/
def ChenHeGlobal (b : a.Potential) (q : ℝ) : Prop :=
  CompactSpace X → ConnectedSpace X → b.Smooth → 0 < n → 2 * (n : ℝ) < q →
    ∀ K : ℝ, 0 < K → ∃ L : ℝ, 0 ≤ L ∧ ∀ φ, b.ChenHeData q K φ →
      b.covariantSobolev 3 q φ ≤ L

/-- The determinant forces F. The W¹ᵠ convention agrees with the W³ᵠ
convention, including the metric factor in the first derivative. -/
theorem chenHeData_iff_covariant (hb : b.Smooth) :
    b.ChenHeData q K φ ↔ a.SmoothScalar φ ∧ b.admissible φ ∧
      (∫ x, φ x ∂b.riemannianVolume) = 0 ∧ a.SmoothScalar (b.relativeDensity φ) ∧
      (∫ x, Real.exp (b.relativeDensity φ x) ∂b.riemannianVolume) =
        b.riemannianVolume.real univ ∧
      b.covariantSobolev 1 q (b.relativeDensity φ) ≤ K := by
  rw [b.chenHeData_iff_relativeDensity]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun reg => ?_
  rw [covariantSobolev_one hb reg]

universe v

/-- A single L works for arbitrary finite reparametrizations. In
particular L is fixed before choosing either flow atlas or any time. -/
theorem ChenHeGlobal.uniform_rechart [CompactSpace X] [ConnectedSpace X]
    (ref : b.ChenHeGlobal q) (hb : b.Smooth) (hn : 0 < n) (hq : 2 * (n : ℝ) < q)
    (hk : 0 < K) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {I : Type v} [Fintype I] (r : a.Rechart I) (φ : X → ℝ),
      (r.pull b).ChenHeData q K φ → (r.pull b).covariantSobolev 3 q φ ≤ L := by
  obtain ⟨L,nn,cap⟩ := ref inferInstance inferInstance hb hn hq K hk
  refine ⟨L,nn,fun {_} _ r φ data => ?_⟩
  have h := (r.chenHeData_iff b).mp data
  rw [r.covariantSobolev hb ((chenHeData_iff_covariant hb).mp h).1]
  exact cap φ h

theorem ChenHeGlobal.rechart [Fintype J] (ref : b.ChenHeGlobal q)
    (r : a.Rechart J) (hb : b.Smooth) : (r.pull b).ChenHeGlobal q := by
  intro compact conn _ hn hq K hk
  obtain ⟨L,nn,cap⟩ := ref.uniform_rechart hb hn hq hk
  exact ⟨L,nn,cap r⟩

/-- The first chart-dependent factor enters only here, after the
global constant L has been selected. -/
theorem ChenHeGlobal.estimate (ref : b.ChenHeGlobal q) : b.ChenHeEstimate q := by
  intro compact conn hb hn hq r K hk
  have pos : 0 < q := lt_trans (by positivity : (0 : ℝ) < 2 * n) hq
  obtain ⟨L,nn,cap⟩ := ref compact conn hb hn hq K hk
  obtain ⟨C,hc,coord⟩ := r.jetMoment_le_covariant MeasureTheory.volume hb 3 pos
  refine ⟨C * L, mul_nonneg hc nn,fun φ data => ?_⟩
  exact (coord φ ((chenHeData_iff_covariant hb).mp data).1).trans
    (mul_le_mul_of_nonneg_left (cap φ data) hc)

/-- Conversely a bound on every fixed finite shrinking suffices. We
need only one such shrinking to pass back to the intrinsic norm. -/
theorem ChenHeEstimate.toGlobal (ref : b.ChenHeEstimate q) : b.ChenHeGlobal q := by
  intro compact conn hb hn hq K hk
  have pos : 0 < q := lt_trans (by positivity : (0 : ℝ) < 2 * n) hq
  obtain ⟨L,nn,cap⟩ := ref compact conn hb hn hq a.shrink K hk
  obtain ⟨C,hc,est⟩ := a.shrink.covariant_le_jetMoment hb 3 pos
  refine ⟨C * L,mul_nonneg hc nn,fun φ data => ?_⟩
  exact (est φ ((chenHeData_iff_covariant hb).mp data).1).trans
    (mul_le_mul_of_nonneg_left (cap φ data) hc)

theorem chenHeGlobal_iff_estimate : b.ChenHeGlobal q ↔ b.ChenHeEstimate q :=
  ⟨ChenHeGlobal.estimate,ChenHeEstimate.toGlobal⟩

/-- The earlier directional input also supplies the global reference. -/
theorem ChenHeLocal.toGlobal (ref : b.ChenHeLocal q) : b.ChenHeGlobal q :=
  ref.estimate.toGlobal

end Kahler.ComplexCover.Potential
