module

public import Kahler.PoissonTest
public import Kahler.GreenComparison
import Kahler.ContinuousPairing
import Kahler.SegmentOperator
import Kahler.Energy.CoverAubinCocycleSegment
import Kahler.TestDensity
import Mathlib.Tactic.Choose

/-! # From individual Poisson solves to the comparison of inverse forms

There is no assumption of a parametrized elliptic inverse. A bound on
the entire log ratio, chosen separately on each compact segment, suffices
for continuity. Only the endpoint lower density bounds enter the result.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open Set MeasureTheory

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X]
  [Fintype κ] [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover ι κ X} {b k u : a.Potential} {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure]
  {ψ φ : X → ℝ} {B L : ℝ} (w : a.Partition)
  (hk : b.Represents k ψ) (hu : k.Represents u φ)
  (pi : UniformMovingPoincare (b.energyFamily w ν))
  (solve : ∀ t ∈ Icc (0 : ℝ) 1, b.PoissonTests (k.segment u t) ν)
include w hk hu pi solve

theorem Represents.segment_poisson : b.SegmentPoisson k u ν := by
  intro f zero
  choose! y mean eq using fun t ht => (solve t ht).centered f zero
  refine ⟨y,?_,mean 0 (left_mem_Icc.mpr zero_le_one),eq⟩
  obtain ⟨K,bound⟩ := b.bounded_segment_ratio k u
  obtain ⟨P,hp,est⟩ := pi.background K
  have rep (t) (ht : t ∈ Icc (0 : ℝ) 1) := hk.symm.diff (hu.segment ht)
  have reg (t) : a.Twice (y t).val := (y t).property
  have cf := a.continuous_test4 f
  refine continuous_poisson_pairing cf (y := fun t => (y t).val)
    (fun t _ => a.continuous_val (y t)) ?_ hp ?_
  · intro t ht
    rw [((rep t ht).poisson_dual (ν := ν) w (reg t) (eq t ht)).1]
    exact (rep t ht).background_poincare w est (bound t ht) _ (reg t) (mean t ht)
  · intro t ht
    refine ⟨fun s x => f.val x + Real.exp (b.ratio (k.segment u s) x) *
      (k.segment u s).laplacian (y t).val x,
      (cf.comp continuous_snd).continuousOn.add (b.continuous_segment_operator k u (reg t)),
      ?_,?_⟩
    · intro x
      simp only [← eq t ht,neg_add_cancel]
    · intro s hs
      exact (rep s hs).poisson_remainder (ν := ν) w (reg s) (eq s hs) cf (reg t)

/-- Tian–Zheng (2.2a), one-sided variational form on C² tests. -/
theorem Represents.green_comparison
    (lowK : ∀ x, -B ≤ b.ratio k x) (lowU : ∀ x, -B ≤ b.ratio u x)
    (cap : ∀ x, |φ x| ≤ L) (hl : 0 ≤ L) :
    k.GreenComparison u ν (b.probability ν) (2 * Real.exp B * L) := by
  obtain ⟨K,bound⟩ := b.bounded_segment_ratio k u
  have left := bound 0 (left_mem_Icc.mpr zero_le_one)
  rw [segment_zero] at left
  obtain ⟨_,_,est⟩ := pi.background K
  exact (hk.segment_poisson w hu pi solve).compare w hk hu lowK lowU cap hl
    (hk.background_poincare w est left)

end Kahler.ComplexCover.Potential
