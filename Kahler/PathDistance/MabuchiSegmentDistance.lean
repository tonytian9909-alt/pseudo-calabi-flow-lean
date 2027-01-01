module

public import Kahler.PathDistance.MabuchiCut
public import Kahler.PathDistance.MabuchiSliceMetric
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-! # Constant-speed segments from minimizing paths

Cutting a minimizer at two times forces the middle distance to realize
the full increment of length. Choosing a time at each prescribed length
then works even for paths with stops or with zero total length.
-/
@[expose] public section
namespace Kahler
open Set

namespace PseudoMetricOn

variable {X : Type*} {d : X → X → ℝ} {S : Set X} (h : PseudoMetricOn d S)
  {φ : ℝ → X} {A : ℝ → ℝ} (slice : ∀ t ∈ Icc (0:ℝ) 1, φ t ∈ S)
  (bound : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, s ≤ t → d (φ s) (φ t) ≤ A t - A s)
  (minimal : A 1 - A 0 ≤ d (φ 0) (φ 1))
include h slice bound minimal

/-- If a bound by increments is sharp at the endpoints, then it is
sharp between any two times, in either order. -/
theorem dist_eq_abs_sub_of_minimal {s t : ℝ} (hs : s ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) : d (φ s) (φ t) = |A s - A t| := by
  have ordered (u) (hu : u ∈ Icc (0:ℝ) 1) (v) (hv : v ∈ Icc (0:ℝ) 1) (le : u ≤ v) :
      d (φ u) (φ v) = |A u - A v| := by
    have hz := left_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
    have ho := right_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
    have mid := bound u hu v hv le
    have nn := (h.nonneg (slice u hu) (slice v hv)).trans mid
    rw [abs_sub_comm,abs_of_nonneg nn]
    have tri := (h.triangle (slice 0 hz) (slice v hv) (slice 1 ho)).trans
      (add_le_add (h.triangle (slice 0 hz) (slice u hu) (slice v hv)) le_rfl)
    exact le_antisymm mid (by
      linarith only [minimal,tri,bound 0 hz u hu hu.1,bound v hv 1 ho hv.2])
  rcases le_total s t with le | le
  · exact ordered s hs t ht le
  rw [h.symm (slice s hs) (slice t ht),abs_sub_comm]
  exact ordered t ht s hs le

/-- Choose representatives on each level of the length function, fixing
both endpoints. Neither separation of points nor a strictly increasing
length function is required. -/
theorem segment_isometry_of_minimal (cont : ContinuousOn A (Icc 0 1)) :
    ∃ ψ : ℝ → X, ψ 0 = φ 0 ∧ ψ 1 = φ 1 ∧
      (∀ t ∈ Icc (0:ℝ) 1, ∃ s ∈ Icc (0:ℝ) 1, ψ t = φ s) ∧
      ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
        d (ψ s) (ψ t) = |s - t| * d (φ 0) (φ 1) := by
  have hz := left_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
  have ho := right_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
  have nn := h.nonneg (slice 0 hz) (slice 1 ho)
  have total := le_antisymm (bound 0 hz 1 ho zero_le_one) minimal
  have hit (t : ℝ) : ∃ s : ℝ, (t = 0 → s = 0) ∧ (t = 1 → s = 1) ∧
      (t ∈ Icc 0 1 → s ∈ Icc 0 1 ∧ A s = t * d (φ 0) (φ 1) + A 0) := by
    by_cases z : t = 0
    · exact ⟨0,by simp [z]⟩
    by_cases o : t = 1
    · exact ⟨1,by simp [o,total]⟩
    by_cases mem : t ∈ Icc 0 1
    · have lo := mul_nonneg mem.1 nn
      have hi := mul_le_of_le_one_left nn mem.2
      have val : t * d (φ 0) (φ 1) + A 0 ∈ Icc (A 0) (A 1) :=
        ⟨le_add_of_nonneg_left lo, le_sub_iff_add_le.mp (hi.trans_eq total)⟩
      obtain ⟨s,hs,eq⟩ := intermediate_value_Icc zero_le_one cont val
      exact ⟨s,fun e => (z e).elim,fun e => (o e).elim,fun _ => ⟨hs,eq⟩⟩
    exact ⟨t,fun e => e,fun e => e,fun m => (mem m).elim⟩
  let ρ (t : ℝ) := (hit t).choose
  have atLen (t : ℝ) (ht : t ∈ Icc 0 1) :
      ρ t ∈ Icc 0 1 ∧ A (ρ t) = t * d (φ 0) (φ 1) + A 0 :=
    (hit t).choose_spec.2.2 ht
  refine ⟨fun t => φ (ρ t),congrArg φ ((hit 0).choose_spec.1 rfl),
    congrArg φ ((hit 1).choose_spec.2.1 rfl),fun t ht => ⟨ρ t,(atLen t ht).1,rfl⟩,?_⟩
  intro s hs t ht
  rw [h.dist_eq_abs_sub_of_minimal slice bound minimal (atLen s hs).1 (atLen t ht).1,
    (atLen s hs).2,(atLen t ht).2,add_sub_add_right_eq_sub,← sub_mul,abs_mul,
    abs_of_nonneg nn]

end PseudoMetricOn

namespace ComplexCover.Form.LocallyKahler
variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [Nonempty X]
  {a : ComplexCover ι κ X} {G : a.Form} {φ : ℝ → X → ℝ}

/-- The image of a minimizing smooth Mabuchi path in the energy slice
contains a constant-speed segment with the same endpoints. -/
theorem segment_isometry_of_minimal (h : G.LocallyKahler) (p : G.SmoothPath φ)
    (slice : ∀ t ∈ Icc (0:ℝ) 1, φ t ∈ G.energySlice)
    (minimal : G.lengthL2 φ ≤ G.distanceL2 (φ 0) (φ 1)) :
    ∃ ψ : ℝ → X → ℝ, ψ 0 = φ 0 ∧ ψ 1 = φ 1 ∧
      (∀ t ∈ Icc (0:ℝ) 1, ∃ s ∈ Icc (0:ℝ) 1, ψ t = φ s) ∧
      ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
        G.distanceL2 (ψ s) (ψ t) = |s - t| * G.distanceL2 (φ 0) (φ 1) := by
  have int := (h.continuous_pathSpeedL2 p).intervalIntegrable (μ := MeasureTheory.volume)
  refine h.distanceL2_pseudoMetricOn.segment_isometry_of_minimal slice ?_ ?_
    (intervalIntegral.continuous_primitive int 0).continuousOn
  · intro s _ t _ le
    exact (p.distanceL2_le_integral le).trans_eq
      (intervalIntegral.integral_interval_sub_left (int 0 t) (int 0 s)).symm
  rw [intervalIntegral.integral_same,sub_zero]
  exact minimal

end ComplexCover.Form.LocallyKahler
end Kahler
