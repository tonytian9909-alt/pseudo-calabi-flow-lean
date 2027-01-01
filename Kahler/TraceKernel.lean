module

public import Kahler.ChartMetric
public import Kahler.ChartDistance
import Kahler.TraceOrder
import Kahler.LocalTrace
import Kahler.LocalDensity

/-! # A fixed gradient test for the kernel of a moving Laplacian

The trace of a metric in the background has mean equal to the complex
dimension. This controls the cost of testing a varying Dirichlet form
against the fixed background gradient, using only a lower volume bound.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MeasureTheory Set

variable {I κ X : Type*} [Fintype I] [DecidableEq I] [Fintype κ]

section
variable [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover I κ X} {b g : a.Potential} {φ f : X → ℝ}
  (w : a.Partition) (ν : Measure (I → ℂ)) [ν.IsAddHaarMeasure]
include w

/-- This trace uses the inverse background metric and the background volume. -/
theorem Represents.mean_trace (h : b.Represents g φ) :
    (∫ x, Wedge.trace (g.frame b x).w ∂b.probability ν) = Fintype.card I := by
  have hf : a.Twice φ := fun i => (h.smooth i).of_le (by norm_num)
  have tr (x : X) : Wedge.trace (g.frame b x).w = b.laplacian φ x + Fintype.card I := by
    rw [h.laplacian_along, b.frame_T_self, g.frame_T_re, sub_add_cancel]
  simp_rw [tr]
  have hi := (b.continuous_laplacian hf).integrable_of_hasCompactSupport
    (μ := b.probability ν) (HasCompactSupport.of_compactSpace _)
  rw [integral_add hi (integrable_const _), b.mean_lap w ν hf, zero_add]
  simp

/-- The test on the left does not change with the moving metric. The
parameter `r` can be chosen after passing to a limit of the right side. -/
theorem Represents.length_le_lap (h : b.Represents g φ) (hf : a.Twice f) {B r : ℝ}
    (low : ∀ x, -B ≤ b.ratio g x) (hr : 0 ≤ r) :
    Real.sqrt r * (∫ x, b.length f x ∂b.probability ν) ≤ (Fintype.card I : ℝ) +
      r * Real.exp B * (-(∫ x, f x * g.laplacian f x ∂g.probability ν)) := by
  have reg := g.continuous_length (f := f) (fun i => (hf i).of_le (by norm_num))
  have transfer := setIntegral_exp_density_le (g := fun x => g.length f x ^ 2)
    (b.continuous_ratio g).neg (exp_density_inv (b.continuous_ratio g) (h.probability_ratio w ν))
    MeasurableSet.univ (fun x _ => neg_le.mp (low x)) (reg.pow 2) (fun _ _ => sq_nonneg _)
  rw [setIntegral_univ, setIntegral_univ, g.energy_lap w ν hf] at transfer
  have bound := b.integral_length_le_trace_add (μ := b.probability ν) (J := univ) g hf hr
  rw [setIntegral_univ, setIntegral_univ, setIntegral_univ, h.mean_trace w ν] at bound
  rw [mul_assoc r]
  exact bound.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left transfer hr))

end

namespace BackgroundDistance
variable [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover I κ X} {b : a.Potential} {f : X → ℝ}
  (d : b.BackgroundDistance) (ν : Measure (I → ℂ)) [ν.IsAddHaarMeasure]
include d

/-- Full support detects vanishing of the continuous gradient. The
background distance then joins any two points by chart segments. -/
theorem constant_of_integral_length_zero (hf : a.Twice f)
    (zero : (∫ x, b.length f x ∂b.probability ν) = 0) : ∀ x y, f x = f y := by
  have c := b.continuous_length (f := f) (fun i => (hf i).of_le (by norm_num))
  have hi := c.integrable_of_hasCompactSupport (μ := b.probability ν)
    (HasCompactSupport.of_compactSpace _)
  have vanish := (integral_eq_zero_iff_of_nonneg (b.length_nonneg f) hi).mp zero
  have eq := (c.ae_eq_iff_eq _ continuous_zero).mp vanish
  have bound := b.test_distance_bound (Chain.Linked.of_isGLB d) hf (le_refl (0:ℝ))
    (fun x => by simp [eq])
  intro x y
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa only [zero_mul] using bound x y))

/-- Apply this after the moving Dirichlet term has vanished for each
fixed parameter. The remaining bound must be independent of `r`. -/
theorem constant_of_length_bound (hf : a.Twice f) {C : ℝ}
    (bound : ∀ r : ℝ, 0 ≤ r → Real.sqrt r * (∫ x, b.length f x ∂b.probability ν) ≤ C) :
    ∀ x y, f x = f y := by
  apply d.constant_of_integral_length_zero ν hf
  have nonneg : 0 ≤ ∫ x, b.length f x ∂b.probability ν := integral_nonneg (b.length_nonneg f)
  rcases nonneg.eq_or_lt with h | h
  · exact h.symm
  obtain ⟨t,ht⟩ := exists_gt (C / (∫ x, b.length f x ∂b.probability ν))
  have le := bound (t ^ 2) (sq_nonneg t)
  rw [Real.sqrt_sq_eq_abs] at le
  exact (((div_lt_iff₀ h).mp ht).not_ge
    ((mul_le_mul_of_nonneg_right (le_abs_self t) h.le).trans le)).elim

end BackgroundDistance
end Kahler.ComplexCover.Potential
