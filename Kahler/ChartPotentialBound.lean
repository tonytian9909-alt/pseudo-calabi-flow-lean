module

public import Kahler.HolderSpaces.JetDirectional
public import Kahler.HolderSpaces.JetRestart
public import Kahler.NormalCover
import Kahler.HolderSpaces.JetAbsorption
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Tactic.NormNum

/-! # From the partition norm to local bounds on total potentials

The restriction is the bounded linear map on the strong space at
the requested exponent. The chart pieces used to measure that norm
need not contain any of the new balls.
-/
@[expose] public section
namespace Kahler.ComplexCover.Partition
open Little Set Metric

variable {I κ X : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [MetricSpace X]
  [CompactSpace X] {a : ComplexCover I κ X} (w : a.Partition)
  (b : a.Potential) {α : ℝ} (ha : 0 < α) (lt : α < 1)
local notation "W" => (I → ℂ)

include ha lt

/-- The additive cost comes from the fixed background, the slope
from the norm of the restriction operator. -/
theorem total_bound_on {i : κ} {K : Set W}
    (hk : IsCompact K) (sub : K ⊆ (a.e i).source) (dense : K ⊆ closure (interior K)) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ v : w.Strong α, ∀ f : W → ℝ,
      (∀ z ∈ K, f z - b.v i z = ev (a.e i z) (w.inclusion α v)) →
      Spatial.Bound α (interior K) (A + B * ‖v‖) 2 f := by
  let : CompactSpace ↥K := isCompact_iff_compactSpace.mp hk
  have restrict : ∃ T : w.Strong α →L[ℝ] Jet α K ℝ, ∀ v, ∀ y : K,
      Jet.ev y (T v) = ev (a.e i y) (w.inclusion α v) :=
    (Coordinates.canonical w ha lt).chartJetMap sub dense
  obtain ⟨T,val⟩ := restrict
  let base : Jet α K ℝ := Jet.ofContDiff ha lt hk (a.e i).open_source sub
    ((b.smooth i).of_le (by norm_num))
  refine ⟨‖base‖,‖T‖,norm_nonneg _,norm_nonneg _,fun v f eq => ?_⟩
  have same (y : K) : f y = Jet.ev y (base + T v) := by
    rw [map_add, val, add_comm]
    exact sub_eq_iff_eq_add.mp (eq y y.property)
  exact ((base + T v).directional same).mono Subset.rfl
    ((norm_add_le _ _).trans (add_le_add le_rfl (T.le_opNorm v)))

/-- Uniform chart constants are chosen before the scalar, the moving
metric and its norm bound. This only uses regularity of the background. -/
theorem total_bound {R : ℝ} (hr : 0 < R)
    (inside : ∀ i, closedBall 0 R ⊆ (a.e i).source)
    (lip : ∀ i, ChartBiLip (a.e i)) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ {u : a.Potential} {φ : X → ℝ}, b.Represents u φ →
      ∀ hf : ∀ i, ContDiffOn ℝ 3 (φ ∘ a.e i) (a.e i).source, ∀ i,
        Spatial.Bound α (ball 0 R) (A + B * holderNorm lip hf w α) 2 (u.v i) := by
  have sub : ball (0 : W) R ⊆ interior (closedBall 0 R) :=
    interior_maximal ball_subset_closedBall isOpen_ball
  have dense : closedBall (0 : W) R ⊆ closure (interior (closedBall 0 R)) :=
    (closure_ball (0 : W) hr.ne').symm.subset.trans (closure_mono sub)
  choose A B _ _ bd using fun i => w.total_bound_on b ha lt
    (isCompact_closedBall _ _) (inside i) dense
  obtain ⟨P,hP⟩ := (finite_range A).bddAbove
  obtain ⟨Q,hQ⟩ := (finite_range B).bddAbove
  refine ⟨max 0 P,max 0 Q,le_max_left _ _,le_max_left _ _,fun {u φ} rep hf i => ?_⟩
  rw [holderNorm_eq _ _ _ ha lt]
  exact (bd i (w.ofChartBiLip lip ha lt hf) (u.v i) (fun z hz => rep i z (inside i hz))).mono sub
    (add_le_add ((hP (mem_range_self i)).trans (le_max_right _ _))
      (mul_le_mul_of_nonneg_right ((hQ (mem_range_self i)).trans (le_max_right _ _))
        (norm_nonneg _)))

end Kahler.ComplexCover.Partition
