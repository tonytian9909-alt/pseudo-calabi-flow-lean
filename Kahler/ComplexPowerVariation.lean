module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Tactic.Ring

/-! # Second variation of a real power of the complex modulus -/
@[expose] public section
namespace Kahler
open Filter
open scoped Topology

/-- A derivative near zero and its derivative at zero suffice for the
quadratic remainder, without a continuous second derivative. -/
theorem quadratic_remainder_zero {f f' : ℝ → ℝ} {l : ℝ}
    (hd : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt f (f' t) t) (hdd : HasDerivAt f' l 0) :
    Tendsto (fun t : ℝ => (f t - f 0 - f' 0 * t) / t^2) (𝓝[≠] 0) (𝓝 (l/2)) := by
  have num : ∀ᶠ t in 𝓝 (0 : ℝ),
      HasDerivAt (fun s => f s - f 0 - f' 0 * s) (f' t - f' 0) t := by
    filter_upwards [hd] with t ht
    simpa only [mul_one] using! (ht.sub_const (f 0)).sub ((hasDerivAt_id' t).const_mul (f' 0))
  have den (t : ℝ) : HasDerivAt (fun s => s^2) (2*t) t := by
    simpa using! (hasDerivAt_id' t).pow 2
  refine HasDerivAt.lhopital_zero_nhdsNE (num.filter_mono nhdsWithin_le_nhds)
    (Eventually.of_forall den) ?_ ?_ ?_ ?_
  · filter_upwards [eventually_mem_nhdsWithin] with t ht
    exact mul_ne_zero two_ne_zero ht
  · apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using num.self_of_nhds.continuousAt.tendsto
  · apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using (den 0).continuousAt.tendsto
  · refine (hdd.tendsto_slope_zero.div_const 2).congr' (Eventually.of_forall fun t => ?_)
    simp only [zero_add, smul_eq_mul, div_eq_mul_inv, mul_inv_rev]
    ring

/-- The pointwise expansion in Tian–Zheng (3.13a). The squared modulus
is positive near zero even for directions where it vanishes elsewhere. -/
theorem complex_power_variation (b : ℝ) (z : ℂ) :
    Tendsto (fun t : ℝ => (‖1 + (t : ℂ) * z‖ ^ b - 1 - b*t*z.re) / t^2)
      (𝓝[≠] 0) (𝓝 (b/2 * (z.im^2 - (1-b)*z.re^2))) := by
  let d := z.re^2 + z.im^2
  let q (t : ℝ) := 1 + 2*z.re*t + d*t^2
  let q' (t : ℝ) := 2*z.re + d*(2*t)
  have zero : q 0 = 1 := by simp [q]
  have dq (t : ℝ) : HasDerivAt q (q' t) t := by
    have h := hasDerivAt_id' t
    simpa [q, q'] using!
      (((h.const_mul (2*z.re)).const_add 1).add ((h.pow 2).const_mul d))
  have ddq : HasDerivAt q' (d*2) 0 := by
    simpa [q'] using (((hasDerivAt_id' (0 : ℝ)).const_mul 2).const_mul d).const_add (2*z.re)
  let F (t : ℝ) := q t ^ (b/2)
  let F' (t : ℝ) := q' t * (b/2) * q t ^ (b/2-1)
  have nz : ∀ᶠ t in 𝓝 (0 : ℝ), q t ≠ 0 :=
    (dq 0).continuousAt.eventually_ne (by rw [zero]; exact one_ne_zero)
  have first : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt F (F' t) t := by
    filter_upwards [nz] with t ht
    exact (dq t).rpow_const (Or.inl ht)
  have second : HasDerivAt F' (2 * (b/2 * (z.im^2 - (1-b)*z.re^2))) 0 := by
    convert (ddq.mul_const (b/2)).mul
      ((dq 0).rpow_const (p := b/2-1) (Or.inl nz.self_of_nhds)) using 1
    simp only [zero, Real.one_rpow, q', d]
    ring
  have value (t : ℝ) : F t = ‖1 + (t : ℂ)*z‖ ^ b := by
    have sq : q t = ‖1 + (t : ℂ)*z‖ ^ 2 := by
      simp [Complex.sq_norm, Complex.normSq_apply, q, d]
      ring
    unfold F
    rw [sq, ← Real.rpow_natCast_mul (norm_nonneg _)]
    norm_num [show 2 * (b / 2) = b by ring]
  have linear : F' 0 = b*z.re := by
    simp only [F', zero, q', Real.one_rpow]
    ring
  have h := quadratic_remainder_zero first second
  rw [show F 0 = 1 by simp [F, zero], linear, mul_div_cancel_left₀ _ two_ne_zero] at h
  refine h.congr' (Eventually.of_forall fun t => ?_)
  rw [value, mul_right_comm b]

end Kahler
