module

public import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith

/-! # A slope bound from differentiable lower supports -/
@[expose] public section
namespace Kahler
open Filter Set Topology

/-- The supporting function may depend on the contact point. No
derivative of f is needed, including at either endpoint. -/
theorem slope_of_lower_support {f : ℝ → ℝ} {C : ℝ} (cf : ContinuousOn f (Icc 0 1))
    (support : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ g : ℝ → ℝ, ∃ c : ℝ, g t = f t ∧
      (∀ s ∈ Icc (0 : ℝ) 1, g s ≤ f s) ∧ HasDerivAt g c t ∧ c ≤ C) :
    f 1 ≤ f 0 + C := by
  by_contra! rise
  obtain ⟨m, hm, gap⟩ := exists_between (show C < f 1 - f 0 by linarith)
  let F (t : ℝ) := f t - m * t
  have cont : ContinuousOn F (Icc 0 1) :=
    cf.sub (continuousOn_const.mul continuousOn_id)
  have gain : F 0 < F 1 := by simp only [F, mul_zero, mul_one]; linarith
  -- Stay below 1, where a maximizer need not admit any support.
  have near := (cont 1 (right_mem_Icc.mpr zero_le_one)).mono_of_mem_nhdsWithin
    (Icc_mem_nhdsLT zero_lt_one)
  have range : ∀ᶠ b in 𝓝[<] (1 : ℝ), b ∈ Ioo 0 1 := Ioo_mem_nhdsLT zero_lt_one
  obtain ⟨b, hb, grow⟩ := (range.and (near.tendsto.eventually (eventually_gt_nhds gain))).exists
  obtain ⟨t, ht, top⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hb.1.le)
    (cont.mono (Icc_subset_Icc_right hb.2.le))
  have pos : 0 < t := ht.1.lt_of_ne fun e =>
    (grow.trans_le (top (right_mem_Icc.mpr hb.1.le))).ne (congrArg F e)
  obtain ⟨g, c, touch, low, dg, hc⟩ := support t ⟨pos, ht.2.trans_lt hb.2⟩
  -- At t the left slopes of g must be at least m, even if t = b.
  have left : ∀ᶠ s in 𝓝[<] t, slope g t s < m :=
    dg.hasDerivWithinAt.limsup_slope_le' (lt_irrefl t) (hc.trans_lt hm)
  have inside : ∀ᶠ s in 𝓝[<] t, s ∈ Ioo 0 t := Ioo_mem_nhdsLT pos
  obtain ⟨s, hs, slope_lt⟩ := (inside.and left).exists
  rw [slope_def_field, div_lt_iff_of_neg (sub_neg.mpr hs.2), touch] at slope_lt
  have hs' : s ∈ Icc 0 b := ⟨hs.1.le, hs.2.le.trans ht.2⟩
  have at_top : f s - m * s ≤ f t - m * t := top hs'
  linarith only [slope_lt, at_top, low s (Icc_subset_Icc_right hb.2.le hs')]

end Kahler
