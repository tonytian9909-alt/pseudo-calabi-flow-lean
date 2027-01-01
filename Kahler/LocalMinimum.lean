module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Tactic.NormNum

/-! # The real Hessian at a local minimum -/
@[expose] public section
namespace Kahler
open Filter Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : E → ℝ} {x : E}

/-- A negative second directional derivative would make the first
derivative strictly negative on a short ray from the minimum. -/
theorem d2_nonneg (h : ContDiffAt ℝ 2 u x) (hm : IsLocalMin u x) (v : E) :
    0 ≤ fderiv ℝ (fderiv ℝ u) x v v := by
  let γ (t : ℝ) := x + t • v
  have path (t : ℝ) : HasDerivAt γ v t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x
  have start : γ 0 = x := by simp [γ]
  have near : Tendsto γ (𝓝[>] 0) (𝓝 x) :=
    start ▸ (path 0).continuousAt.continuousWithinAt
  have d := (h.fderiv_right (m := 1) (by norm_num)).differentiableAt_one.hasFDerivAt
  have dv := ((ContinuousLinearMap.apply ℝ ℝ) v).hasFDerivAt.comp x d
  have slope := (dv.hasLineDerivAt v).tendsto_slope_zero_right
  by_contra! neg
  have ray : ∀ᶠ t in 𝓝[>] (0 : ℝ), u x ≤ u (γ t) ∧
      DifferentiableAt ℝ u (γ t) ∧ fderiv ℝ u (γ t) v < 0 := by
    have low : ∀ᶠ y in 𝓝 x, u x ≤ u y := hm
    filter_upwards [near.eventually low, near.eventually (h.eventually (by norm_num)),
      slope.eventually (gt_mem_nhds neg), self_mem_nhdsWithin] with t ht hd hs ht0
    refine ⟨ht, hd.differentiableAt (by norm_num), ?_⟩
    change t⁻¹ * (fderiv ℝ u (γ t) v - fderiv ℝ u x v) < 0 at hs
    simpa [hm.fderiv_eq_zero] using neg_of_mul_neg_right hs (inv_pos.mpr ht0).le
  obtain ⟨b,hb,sub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp ray
  have deriv (t : ℝ) (ht : t ∈ Icc 0 b) :
      HasDerivAt (u ∘ γ) (fderiv ℝ u (γ t) v) t := by
    have hd : DifferentiableAt ℝ u (γ t) := by
      rcases ht.1.eq_or_lt with e | lt
      · rw [← e, start]
        exact h.differentiableAt (by norm_num)
      · exact (sub ⟨lt,ht.2⟩).2.1
    exact hd.hasFDerivAt.comp_hasDerivAt t (path t)
  obtain ⟨t,ht,eq⟩ := exists_hasDerivAt_eq_slope (u ∘ γ) (fun t => fderiv ℝ u (γ t) v) hb
    (fun t ht => (deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht => deriv t (Ioo_subset_Icc_self ht))
  rw [Function.comp_apply, Function.comp_apply, start] at eq
  exact (sub (Ioo_subset_Ioc_self ht)).2.2.not_ge
    (eq.symm ▸ div_nonneg (sub_nonneg.mpr (sub (right_mem_Ioc.mpr hb)).1) (sub_nonneg.mpr hb.le))

end Kahler
