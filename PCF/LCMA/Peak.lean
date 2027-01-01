module

public import PCF.LCMA.RescaledBalls
public import Kahler.PeakBarrier
import Mathlib.Tactic.Linarith

/-! # From unregularized peaks to the distance barrier

Extremals supplies local exponential decay for a holomorphic function
with a prescribed value at its pole. The power p = b/2 can
depend on the solution, scale and center. The exponent c = 1/c₀ of
the metric potential, the chart radius and the decay loss cannot.
-/
@[expose] public section
namespace PCF.LCMA
open Kahler ComplexCover Set

variable {ι κ X H : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X]
  {a : ComplexCover ι κ X} {b : a.Potential} {d : Family H X} {p : H → b.SameClass}
  {B : ℝ} {δ : H → ℝ → X → X → ℝ}

/-- The part of (3.49) needed on the closed background ball. The
weight is unnormalized because the same integral occurs on both sides. -/
def LocalPeaks (d : Family H X) (p : H → b.SameClass) (B : ℝ)
    (δ : H → ℝ → X → X → ℝ) : Prop :=
  ∃ c C U T : ℝ, 0 < c ∧ 0 ≤ C ∧ 0 < U ∧ 0 < T ∧
    ∀ h, (∀ x, |d.F h x| ≤ B) → ∀ r, 0 < r → r ≤ T → ∀ k : a.Potential,
      k.Represents (p h).val (fun x => -r * b.ratio k x) → ∀ q,
      ∃ (i : κ) (g : (ι → ℂ) → ℂ) (α : ℝ), 0 < α ∧ α ≤ 1 ∧
        Metric.closedBall q U ⊆ (a.e i).target ∧ g ((a.e i).symm q) = 1 ∧
        (∀ x ∈ Metric.closedBall q U, ContDiffAt ℂ 2 g ((a.e i).symm x)) ∧
        ∀ x ∈ Metric.closedBall q U, k.weight i g (c/r) α x ≤
          C * Real.exp (-δ h r q x) * k.weight i g (c/r) α q

theorem LocalPeaks.barriers [CompactSpace X] (peaks : LocalPeaks d p B δ)
    (cmp : DistanceComparison d B δ) (solve : ∀ h, ImplicitSolvableAt (p h))
    (density : ∀ h, b.ratio (p h).val = d.F h) :
    FixedBarriers d p B δ := by
  obtain ⟨c,C,U,T,hc,hC,hu,ht,build⟩ := peaks
  refine ⟨Potential.barrierCost B c C,U,min T 1,hc.trans_le (le_max_left _ _),hu,
    lt_min ht zero_lt_one,?_⟩
  intro h hf r hr rt q
  have one := rt.trans (min_le_right _ _)
  obtain ⟨k,hk⟩ := solve h r hr one
  obtain ⟨i,g,α,ha,hi,sub,pole,reg,decay⟩ :=
    build h hf r hr (rt.trans (min_le_left _ _)) k hk q
  have size (y) (hy : y ∈ (a.e i).source) :
      |(p h).val.v i y - k.v i y| ≤ r*B := by
    rw [hk i y hy,abs_mul,abs_neg,abs_of_pos hr]
    rw [← density] at hf
    exact mul_le_mul_of_nonneg_left (hk.implicit_density hr hf _) hr.le
  obtain ⟨v,hv,center,bound⟩ := Potential.peak_barrier (isCompact_closedBall _ _) sub
    (Metric.mem_closedBall_self hu.le) (cmp.continuous h hf r hr one q).continuousOn
    hr hc hC size reg pole ha hi decay
  have inc : {x | dist q x < U} ⊆ Metric.closedBall q U :=
    fun x hx => Metric.mem_closedBall.mpr ((dist_comm x q).trans_le (le_of_lt hx))
  refine ⟨v,fun j => (hv j).mono (inter_subset_inter_right _ (preimage_mono inc)),center,?_⟩
  intro x hx
  obtain ⟨low,upper,reg⟩ := bound x (inc hx)
  exact ⟨(le_add_of_nonneg_right zero_le_one).trans low,upper,reg⟩

end PCF.LCMA
