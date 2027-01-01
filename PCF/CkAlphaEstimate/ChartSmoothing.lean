module

public import PCF.CkAlphaEstimate.CompactSmoothing
public import Kahler.HolderSpaces.UnitBallNorm

/-! # Simultaneous potential and velocity estimates on finitely many charts -/
@[expose] public section
namespace PCF.ParabolicTheory.Operator
open Set Metric Kahler.Spatial

variable {E F W κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [Finite κ]
  {G : Operator E F}

theorem Theory.chart_smoothing (th : G.Theory) {K : Set E} (hk : IsCompact K)
    (sub : K ⊆ G.U) (e : κ → W → F →L[ℝ] ℝ)
    (tr : ∀ i, ∀ y ∈ closedBall (0 : W) 1, G.Translates (e i) y) :
    ∃ T : ℝ, 0 < T ∧ ∀ t ∈ Ioo 0 T, ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ v : ℝ → E, v 0 ∈ K → G.Solution v (Icc 0 t) →
        ballNorm (fun i z => e i z (G.ι (v t))) k ≤ C ∧
        OnBalls (fun i z => e i z (G.velocity (v t))) ∧
        ballNorm (fun i z => e i z (G.velocity (v t))) k ≤ C := by
  let := FiniteDimensional.completeSpace ℝ W
  obtain ⟨T,hT,smooth⟩ := th.compact_smoothing (W := W) hk sub
  refine ⟨T,hT,?_⟩
  intro t ht k
  choose M _ bd using fun i => smooth t ht (e i) _ (isCompact_closedBall _ _) (tr i) k
  obtain ⟨R,hR⟩ := (finite_range M).bddAbove
  have cap (i : κ) : M i ≤ max 0 R := (hR (mem_range_self i)).trans (le_max_right _ _)
  refine ⟨max 0 R,le_max_left _ _,fun v hv sol => ⟨ballNorm_le (le_max_left _ _) ?_,
    fun i y hy => (bd i v hv sol y hy).1,ballNorm_le (le_max_left _ _) ?_⟩⟩
  · exact fun i j hj y hy =>
      ((bd i v hv sol y (ball_subset_closedBall hy)).2 j hj).1.trans (cap i)
  · exact fun i j hj y hy =>
      ((bd i v hv sol y (ball_subset_closedBall hy)).2 j hj).2.trans (cap i)

end PCF.ParabolicTheory.Operator
