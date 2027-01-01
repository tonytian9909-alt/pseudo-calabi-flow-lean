module

public import Kahler.Pluripotential.DecreasingProduct
public import Kahler.VariationDensity
public import Kahler.CoverShift
public import Kahler.Energy.CoverAubinRicci
import Mathlib.Tactic.Linarith

/-! # Simultaneous variation tests for two decreasing sequences

A small positive multiple of any fourth-order test is the difference
of two admissible functions above both sequences. Their heights and
their common lower bound are fixed before the segment parameter.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open Set MeasureTheory Filter
open scoped Topology

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X]
    [CompactSpace X] [Nonempty X] [Fintype κ] [MeasurableSpace X] [BorelSpace X]
    {a : ComplexCover ι κ X} {b : a.Potential} {f : X → ℝ}
    {u v : ℕ → a.Potential} {φ ψ : ℕ → X → ℝ}
    (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

omit [Fintype κ] [MeasurableSpace X] [BorelSpace X] [Nonempty X] in
theorem DecreasesTo.common_tests (h : b.DecreasesTo f u φ) (k : b.DecreasesTo f v ψ)
    (lower : ∃ L : ℝ, ∀ x, L ≤ f x) (g : a.Test4) :
    ∃ (p q : a.Potential) (P Q : X → ℝ) (r M : ℝ),
      b.Represents p P ∧ b.Represents q Q ∧ 0 < r ∧
      (∀ x, P x - Q x = r * g.val x) ∧
      ∀ j x, P x - φ j x ∈ Icc 0 M ∧ Q x - φ j x ∈ Icc 0 M ∧
        P x - ψ j x ∈ Icc 0 M ∧ Q x - ψ j x ∈ Icc 0 M := by
  have small := (b.eventually_admissible g).filter_mono (nhdsWithin_le_nhds (s := Ioi 0))
  obtain ⟨r,hr,p,hp⟩ := (eventually_mem_nhdsWithin.and small).exists
  obtain ⟨L,lo⟩ := lower
  have bound (z : X → ℝ) (hz : Continuous z) : ∃ C : ℝ, ∀ x, |z x| ≤ C := by
    simpa only [Real.norm_eq_abs] using
      (HasCompactSupport.of_compactSpace _).exists_bound_of_continuous hz
  obtain ⟨A,hA⟩ := bound (φ 0) (a.continuous_test (h.represents 0).twice)
  obtain ⟨B,hB⟩ := bound (ψ 0) (a.continuous_test (k.represents 0).twice)
  obtain ⟨C,hC⟩ := bound (r • g.val) (continuous_const.mul (a.continuous_test4 g))
  let D := max A B + C
  refine ⟨_,_,_,_,r,D+C-L,hp.shift (-D),b.represents_self.shift (-D),hr,?_,?_⟩
  · intro x
    simp
  intro j x
  have l₁ := (lo x).trans (le_of_tendsto (h.pointwise x)
    (eventually_atTop.2 ⟨j,fun i hi => h.antitone hi x⟩))
  have l₂ := (lo x).trans (le_of_tendsto (k.pointwise x)
    (eventually_atTop.2 ⟨j,fun i hi => k.antitone hi x⟩))
  have a₁ := (h.antitone (Nat.zero_le j) x).trans
    ((abs_le.mp (hA x)).2.trans (le_max_left A B))
  have a₂ := (k.antitone (Nat.zero_le j) x).trans
    ((abs_le.mp (hB x)).2.trans (le_max_right A B))
  have xC := abs_le.mp (hC x)
  simp only [D,Pi.zero_apply,mem_Icc]
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,
    ⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

end Kahler.ComplexCover.Potential
