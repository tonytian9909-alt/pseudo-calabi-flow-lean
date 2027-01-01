module

public import Kahler.PathDistance.OrbitMinimum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-! # Quantitative estimates for nearest points

The comparison at a fixed target gives a quadratic gap and convergence
of every minimizing sequence. If the witnesses are actual midpoints,
iterating along the segment from the nearest point gives the sharp
Pythagorean inequality. All conclusions use only the distance on a slice.
-/
@[expose] public section
namespace Kahler
open Filter Set
open scoped Topology

variable {X : Type*} {O : Set X}

/-- Each halving improves the coefficient of the squared radius from
c to (1+c)/2. This needs only radial steps and a lower bound on F. -/
theorem midpoint_lower_bound (F r : X → ℝ) {L : ℝ} (low : ∀ y ∈ O, L ≤ F y)
    (step : ∀ y ∈ O, ∃ m ∈ O, r m = r y / 2 ∧ F m ≤ (L + F y) / 2 - r y ^ 2 / 4)
    {y : X} (hy : y ∈ O) : L + r y ^ 2 ≤ F y := by
  have approx (n : ℕ) : ∀ z ∈ O, L + (1 - (1/2:ℝ)^n) * r z ^ 2 ≤ F z := by
    induction n with
    | zero => simpa using low
    | succ n ih =>
      intro z hz
      obtain ⟨m,hm,half,cmp⟩ := step z hz
      have bound := ih m hm
      rw [half] at bound
      rw [pow_succ]
      linarith only [bound,cmp]
  have decay := tendsto_pow_atTop_nhds_zero_of_lt_one
    (half_pos (zero_lt_one : (0:ℝ) < 1)).le (half_lt_self zero_lt_one)
  have lim := (((decay.const_sub 1).mul_const (r y ^ 2)).const_add L)
  rw [sub_zero,one_mul] at lim
  exact le_of_tendsto lim (Eventually.of_forall fun n => approx n y hy)

namespace PseudoMetricOn
variable {d : X → X → ℝ} {S : Set X} (h : PseudoMetricOn d S) {g p y : X}
  (hg : g ∈ S) (sub : O ⊆ S)
include h hg sub

section Comparison
variable (mid : ∀ x ∈ O, ∀ y ∈ O, ∃ m ∈ O,
    d g m ^ 2 ≤ (d g x ^ 2 + d g y ^ 2) / 2 - d x y ^ 2 / 4)
  (hp : p ∈ O) (near : ∀ x ∈ O, d g p ≤ d g x)
include mid hp near

/-- Even a comparison witness with no prescribed distances to the
endpoints yields a gap with coefficient 1/2. -/
theorem nearest_half_sq_le (hy : y ∈ O) :
    d g p ^ 2 + d p y ^ 2 / 2 ≤ d g y ^ 2 := by
  obtain ⟨m,hm,cmp⟩ := mid p hp y hy
  have low := pow_le_pow_left₀ (h.nonneg hg (sub hp)) (near m hm) 2
  linarith only [low,cmp]

/-- Convergence is measured in d, also for nets eventually on the orbit.
Separation and any topology on the ambient space are unnecessary. -/
theorem tendsto_nearest_of_minimizing {I : Type*} {l : Filter I} {u : I → X}
    (mem : ∀ᶠ i in l, u i ∈ O) (lim : Tendsto (fun i => d g (u i)) l (𝓝 (d g p))) :
    Tendsto (fun i => d p (u i)) l (𝓝 0) := by
  have bound := (((lim.pow 2).sub_const (d g p ^ 2)).const_mul 2).sqrt
  rw [sub_self,mul_zero,Real.sqrt_zero] at bound
  refine squeeze_zero' (mem.mono fun _ hi => h.nonneg (sub hp) (sub hi)) ?_ bound
  filter_upwards [mem] with i hi
  exact Real.le_sqrt_of_sq_le (by linarith only [h.nearest_half_sq_le hg sub mid hp near hi])

end Comparison

/-- For genuine midpoints the squared distance to the nearest point
enters with coefficient one. Only the first half of each segment is used. -/
theorem nearest_pythagorean
    (mid : ∀ x ∈ O, ∀ y ∈ O, ∃ m ∈ O, d x m = d x y / 2 ∧ d m y = d x y / 2 ∧
      d g m ^ 2 ≤ (d g x ^ 2 + d g y ^ 2) / 2 - d x y ^ 2 / 4)
    (hp : p ∈ O) (near : ∀ x ∈ O, d g p ≤ d g x) (hy : y ∈ O) :
    d g p ^ 2 + d p y ^ 2 ≤ d g y ^ 2 := by
  refine midpoint_lower_bound (fun z => d g z ^ 2) (d p)
    (fun z hz => pow_le_pow_left₀ (h.nonneg hg (sub hp)) (near z hz) 2) ?_ hy
  intro z hz
  obtain ⟨m,hm,half,_,cmp⟩ := mid p hp z hz
  exact ⟨m,hm,half,cmp⟩

end PseudoMetricOn
end Kahler
