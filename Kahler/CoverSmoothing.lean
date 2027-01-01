module

public import Kahler.CoverApproximation
public import Kahler.FiniteSampling
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # A common smoothing scale on a finite complex cover

The prescribed cutoffs select the compact pieces used by the derivative
seminorm. For sampling at a given radius we build a second, finer partition
from bumps supported inside single charts. The transition laws preserve
the regularity of each bump up to order four.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover
open Filter Set Metric
open scoped Topology

variable {ι κ M : Type*} [Fintype ι] [MetricSpace M] (a : ComplexCover ι κ M)
  {σ : ℝ}

/-- Extend a compactly supported local scalar by zero, up to the order
of differentiability of the transition maps. -/
theorem contDiffOn_indicator {n : WithTop ℕ∞} (hn : n ≤ 4)
    {i : κ} {g : (ι → ℂ) → ℝ} (hg : ContDiff ℝ n g)
    (hc : HasCompactSupport g) (hs : tsupport g ⊆ (a.e i).source) :
    ∀ j, ContDiffOn ℝ n ((a.e i).target.indicator (g ∘ (a.e i).symm) ∘ a.e j)
      (a.e j).source := by
  let f := (a.e i).target.indicator (g ∘ (a.e i).symm)
  have ht : tsupport f ⊆ (a.e i).target := (Cutoff.in_coordinates (a.e i).symm hc hs).2
  intro j
  refine (a.e j).open_source.contDiffOn_iff.mpr fun z hz => ?_
  by_cases hi : a.e j z ∈ (a.e i).target
  · have he : f ∘ a.e j =ᶠ[𝓝 z] g ∘ a.tr j i := by
      filter_upwards [((a.e j).continuousAt hz).eventually
        ((a.e i).open_target.mem_nhds hi)] with y hy
      exact indicator_of_mem hy _
    have h : ContDiffAt ℝ n (a.tr j i) z :=
      ((a.transition j i z hz hi).restrict_scalars ℝ).of_le hn
    exact (hg.contDiffAt.comp z h).congr_of_eventuallyEq he
  · have he := notMem_tsupport_iff_eventuallyEq.mp (mt (@ht _) hi)
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (he.comp_tendsto ((a.e j).continuousAt hz).tendsto)

theorem test_indicator {i : κ} {g : (ι → ℂ) → ℝ} (hg : ContDiff ℝ 2 g)
    (hc : HasCompactSupport g) (hs : tsupport g ⊆ (a.e i).source) :
    (a.e i).target.indicator (g ∘ (a.e i).symm) ∈ a.Test :=
  a.contDiffOn_indicator (by norm_num) hg hc hs

theorem exists_chart_bump {n : WithTop ℕ∞} (hn : n ≤ 4) (hσ : 0 < σ) (x : M) :
    ∃ f : M → ℝ, (∀ i, ContDiffOn ℝ n (f ∘ a.e i) (a.e i).source) ∧
      0 < f x ∧ (∀ y, 0 ≤ f y) ∧ ∀ y, f y ≠ 0 → dist y x ≤ σ := by
  let e := a.e (a.index x)
  have hx : e (a.point x) ∈ ball x σ := by
    rw [show e _ = _ from a.point_eq x]
    exact mem_ball_self hσ
  have h : e.source ∩ e ⁻¹' ball x σ ∈ 𝓝 (a.point x) :=
    inter_mem (e.open_source.mem_nhds (a.point_mem x))
      ((e.continuousAt (a.point_mem x)) (isOpen_ball.mem_nhds hx))
  obtain ⟨R, hr, hs⟩ := nhds_basis_closedBall.mem_iff.mp h
  let g : ContDiffBump (a.point x) := ⟨R/2, R, half_pos hr, half_lt_self hr⟩
  have hk : tsupport g ⊆ e.source ∩ e ⁻¹' ball x σ := by rw [g.tsupport_eq]; exact hs
  have hg : ContDiff ℝ 4 g := g.contDiff
  refine ⟨_, a.contDiffOn_indicator (i := a.index x) hn (hg.of_le hn) g.hasCompactSupport
    (hk.trans inter_subset_left), ?_, ?_, ?_⟩
  · change 0 < e.target.indicator (g ∘ e.symm) x
    rw [indicator_of_mem (a.mem x), Function.comp_apply]
    exact g.pos_of_mem_ball (mem_ball_self g.rOut_pos)
  · intro y
    exact indicator_nonneg (fun _ _ => g.nonneg) _
  · intro y hy
    change e.target.indicator (g ∘ e.symm) y ≠ 0 at hy
    have hm : y ∈ e.target := by_contra fun h => hy (indicator_of_notMem h _)
    rw [indicator_of_mem hm] at hy
    have hball := (hk (subset_tsupport g (Function.mem_support.mpr hy))).2
    rw [mem_preimage, e.right_inv hm] at hball
    exact (mem_ball.mp hball).le

theorem test_bump (hσ : 0 < σ) (x : M) :
    ∃ f : a.Test, 0 < a.val f x ∧ (∀ y, 0 ≤ a.val f y) ∧
      ∀ y, a.val f y ≠ 0 → dist y x ≤ σ := by
  obtain ⟨f, hf, h⟩ := a.exists_chart_bump (n := 2) (by norm_num) hσ x
  exact ⟨⟨f, hf⟩, h⟩

theorem val_sum {J : Type*} [Fintype J] (f : J → a.Test) (x : M) :
    a.val (∑ i, f i) x = ∑ i, a.val (f i) x := by
  change a.Test.subtype (∑ i, f i) x = _
  rw [map_sum, Finset.sum_apply]
  rfl

variable [CompactSpace M]

/-- The centers and partition depend on the radius alone. -/
theorem test_partition (hσ : 0 < σ) :
    ∃ s : Finset M, ∃ ψ : s → a.Test,
      (∀ i y, 0 ≤ a.val (ψ i) y) ∧ (∀ y, ∑ i, a.val (ψ i) y = 1) ∧
      ∀ i y, a.val (ψ i) y ≠ 0 → dist y i.val ≤ σ := by
  choose φ hp hn hs using a.test_bump hσ
  obtain ⟨s, h⟩ := isCompact_univ.elim_finite_subcover
    (fun x => {y | 0 < a.val (φ x) y})
    (fun x => isOpen_lt continuous_const (a.continuous_val (φ x)))
    (fun x _ => mem_iUnion.mpr ⟨x, hp x⟩)
  let S := ∑ i : s, φ i.val
  have pos (y : M) : 0 < a.val S y := by
    obtain ⟨i, hi, hiy⟩ := mem_iUnion₂.mp (h (mem_univ y))
    unfold S
    rw [a.val_sum]
    exact Finset.sum_pos' (fun j _ => hn j.val y)
      ⟨⟨i, hi⟩, Finset.mem_univ _, hiy⟩
  let ψ (i : s) : a.Test := ⟨a.val (φ i.val) / a.val S, fun j =>
    (a.smooth _ j).div (a.smooth S j) (fun y _ => (pos _).ne')⟩
  refine ⟨s, ψ, fun i y => div_nonneg (hn _ _) (pos _).le, ?_, ?_⟩
  · intro y
    change ∑ i : s, a.val (φ i.val) y / a.val S y = 1
    rw [← Finset.sum_div, ← a.val_sum, div_self (pos y).ne']
  · intro i y hy
    exact hs i.val y (fun h₀ => hy (by change a.val (φ i.val) y / _ = _; rw [h₀, zero_div]))

/-- Sample after subtracting a common constant. An oscillation bound
therefore suffices for every seminorm which annihilates constants. -/
theorem partition_smoothing (d : Seminorm ℝ a.Test) (hd : ∀ c, d (a.constant c) = 0)
    {B : ℝ} (hB : 0 ≤ B) (hσ : 0 < σ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : M → ℝ, (∀ x y, |v x - v y| ≤ B) →
      ∀ δ : ℝ, (∀ x y, dist x y ≤ σ → |v x - v y| ≤ δ) →
      ∃ f : a.Test, (∀ x, |v x - a.val f x| ≤ δ) ∧ d f ≤ C := by
  obtain ⟨s, ψ, hn, h₁, hs⟩ := a.test_partition hσ
  let T := FiniteSampling.sample ψ Subtype.val
  have eval (v : M → ℝ) (x : M) :
      a.val (T v) x = ∑ i : s, v i.val * a.val (ψ i) x := by
    unfold T
    rw [FiniteSampling.sample_apply, a.val_sum]
    rfl
  have one : T 1 = a.constant 1 := by
    refine Subtype.ext (funext fun x => ?_)
    change a.val (T 1) x = 1
    simp only [eval, Pi.one_apply, one_mul, h₁]
  refine ⟨B * ∑ i, d (ψ i), mul_nonneg hB (Finset.sum_nonneg fun _ _ => apply_nonneg _ _),
    fun v hv δ he => ⟨T v, fun x => ?_, ?_⟩⟩
  · rw [eval]
    exact FiniteSampling.error (fun i => hn i x) (h₁ x) fun i hi => he x _ (hs i x hi)
  · exact FiniteSampling.oscillation_bound ψ Subtype.val v d
      ((congrArg d one).trans (hd 1)) hv

namespace Partition
variable {a} [DecidableEq ι] [Fintype κ] (w : a.Partition)

/-- Fix the scale after bounding the finite sampling operator, before
choosing a function or a moving metric. -/
theorem smooths {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ) {ω : ℝ → ℝ} (hw : Modulus ω) :
    ∃ s : SmoothingScale ω δ, s.r < ρ ∧ s.W s.r = δ ∧ s.Smooths a.val w.seminorm := by
  refine SmoothingScale.of_approximation a.val w.seminorm a.continuous_val hδ hρ hw ?_
  intro σ B hσ hB
  obtain ⟨C, hc, smooth⟩ := a.partition_smoothing w.seminorm w.seminorm_constant hB hσ
  exact ⟨C, hc, fun v near far => smooth v far δ near⟩

end Partition
end Kahler.ComplexCover
