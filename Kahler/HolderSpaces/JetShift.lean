module

public import Kahler.HolderSpaces.JetRestart

/-! # Constant shifts in the chart Hölder norm

Constant fields have zero increments and zero derivatives. The bound on
their norm remains valid on an empty chart piece.
-/
@[expose] public section
namespace Kahler

namespace Little
variable {X W B : Type*} [MetricSpace X] [CompactSpace X]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup B] [NormedSpace ℝ B]
  {α : ℝ}

theorem norm_le_of_constant {u : Space α X B} {b : B} (h : ∀ x, ev x u = b) :
    ‖u‖ ≤ ‖b‖ := by
  rw [norm_def, max_le_iff, ContinuousMap.norm_le _ (norm_nonneg b),
    ContinuousMap.norm_le _ (norm_nonneg b)]
  have e : ∀ x, forget u x = b := h
  refine ⟨fun x => (congrArg norm (e x)).le, fun z => ?_⟩
  rw [increments_apply, quotient, e, e, sub_self, smul_zero, norm_zero]
  exact norm_nonneg _

theorem Jet.norm_const_le {K : Set W} [CompactSpace ↥K] (b : B) :
    ‖Jet.const (β := α) (K := K) b‖ ≤ ‖b‖ := by
  rw [Jet.norm_def]
  refine max_le (norm_le_of_constant (fun _ => rfl)) ?_
  change max ‖(0 : Space α ↥K (W →L[ℝ] B))‖ ‖(0 : Space α ↥K (W →L[ℝ] W →L[ℝ] B))‖ ≤ ‖b‖
  rw [norm_zero, norm_zero, max_self]
  exact norm_nonneg _

end Little

namespace ComplexCover.Partition
open Little
variable {I κ X : Type*} [Fintype I] [Fintype κ] [MetricSpace X] [CompactSpace X]
  {a : ComplexCover I κ X} {α : ℝ} {f : X → ℝ}
  (lip : ∀ i, ChartBiLip (a.e i))
  (hf : ∀ i, ContDiffOn ℝ 3 (f ∘ a.e i) (a.e i).source) (w : a.Partition)

theorem norm_strongConst_le (α d : ℝ) : ‖w.strongConst α d‖ ≤ |d| := by
  rw [← Real.norm_eq_abs]
  change ‖(w.strongConst α d).val‖ ≤ ‖d‖
  rw [Prod.norm_def, max_le_iff, pi_norm_le_iff_of_nonneg (norm_nonneg d)]
  exact ⟨norm_le_of_constant (w.ev_strongConst α d), fun _ => Jet.norm_const_le d⟩

theorem abs_le_holderNorm (ha : 0 < α) (lt : α < 1) (x : X) :
    |f x| ≤ holderNorm lip hf w α := by
  rw [holderNorm_eq lip hf w ha lt, ← Real.norm_eq_abs, ← w.ev_ofChartBiLip lip ha lt hf x]
  exact (norm_ev_le _ x).trans (norm_fst_le (w.ofChartBiLip lip ha lt hf).val)

theorem holderNorm_congr {g : X → ℝ}
    (hg : ∀ i, ContDiffOn ℝ 3 (g ∘ a.e i) (a.e i).source) (e : f = g) :
    holderNorm lip hf w α = holderNorm lip hg w α := by subst g; rfl

theorem holderNorm_sub_const (α d : ℝ) :
    holderNorm (f := fun x => f x - d) lip (fun i => (hf i).sub contDiffOn_const) w α ≤
      holderNorm lip hf w α + |d| := by
  by_cases h : 0 < α ∧ α < 1
  · have e : w.ofChartBiLip (f := fun x => f x - d) lip h.1 h.2
        (fun i => (hf i).sub contDiffOn_const) =
        w.ofChartBiLip lip h.1 h.2 hf - w.strongConst α d := by
      apply w.inclusion_injective α
      apply Little.sep
      exact fun _ => rfl
    rw [holderNorm_eq _ _ _ h.1 h.2, holderNorm_eq _ _ _ h.1 h.2, e]
    exact (_root_.norm_sub_le _ _).trans (add_le_add le_rfl (w.norm_strongConst_le α d))
  · simp [holderNorm, h]

end ComplexCover.Partition
end Kahler
