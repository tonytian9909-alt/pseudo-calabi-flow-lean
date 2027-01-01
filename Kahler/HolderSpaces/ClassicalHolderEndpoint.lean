module

public import Kahler.HolderSpaces.LittleHolder
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.NormNum

/-! # The endpoint obstruction for ordinary second-order Hölder data

A one-dimensional local example for each exponent. Integrate |x|^α
twice. Its full Hessian quotient is bounded but fails continuity at
the diagonal even on arbitrarily small neighborhoods of the origin.
-/
@[expose] public section
namespace Kahler.Little
open Set Filter Metric
open scoped Topology

private theorem twice_primitive {h : ℝ → ℝ} (ch : Continuous h) :
    ∃ f : ℝ → ℝ, ContDiff ℝ 2 f ∧ deriv (deriv f) = h := by
  have primitive (g : ℝ → ℝ) (c : Continuous g) :
      ∃ F : ℝ → ℝ, Differentiable ℝ F ∧ deriv F = g := by
    let F (x : ℝ) := ∫ t in (0:ℝ)..x, g t
    have d (x : ℝ) : HasDerivAt F (g x) x :=
      intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable 0 x)
        (c.stronglyMeasurableAtFilter _ _) c.continuousAt
    exact ⟨F, fun x => (d x).differentiableAt, funext fun x => (d x).deriv⟩
  obtain ⟨g, dg, hg⟩ := primitive h ch
  obtain ⟨f, df, hf⟩ := primitive g dg.continuous
  refine ⟨f, ?_, by rw [hf, hg]⟩
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv,
    hf, contDiff_one_iff_deriv, hg]
  exact ⟨df, by simp, dg, ch⟩

/-- The classical α bound alone cannot justify imposing continuity of
the Hessian quotient at that same exponent. -/
theorem classical_endpoint_obstruction {α : ℝ} (ha : 0 < α) (lt : α < 1) :
    ∃ f : ℝ → ℝ, ContDiff ℝ 2 f ∧
      (∀ x y, |deriv (deriv f) x - deriv (deriv f) y| ≤ dist x y ^ α) ∧
      ∀ U ∈ 𝓝 (0:ℝ), ¬ContinuousOn (quotient α (deriv (deriv f))) (U ×ˢ U) := by
  let h (x : ℝ) := |x| ^ α
  have ch : Continuous h := continuous_id.abs.rpow_const (fun _ => .inr ha.le)
  obtain ⟨f, df, hf⟩ := twice_primitive ch
  refine ⟨f, df, ?_⟩
  rw [hf]
  have bound (x y : ℝ) : h x - h y ≤ dist x y ^ α := by
    apply sub_le_iff_le_add.mpr
    have up : |x| ≤ dist x y + |y| := by
      rw [Real.dist_eq]
      exact (sub_le_iff_le_add.mp ((le_abs_self _).trans (abs_abs_sub_abs_le_abs_sub x y)))
    exact (Real.rpow_le_rpow (abs_nonneg _) up ha.le).trans
      (Real.rpow_add_le_add_rpow dist_nonneg (abs_nonneg _) ha.le lt.le)
  refine ⟨fun x y => abs_sub_le_iff.mpr ⟨bound x y, by rw [dist_comm]; exact bound y x⟩, ?_⟩
  intro U hu on
  have c : ContinuousAt (quotient α h) (0,0) := on.continuousAt (prod_mem_nhds hu hu)
  have lim : Tendsto (fun x : ℝ => quotient α h (x,0)) (𝓝[>] 0) (𝓝 0) := by
    have right : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [quotient_diag, Function.comp_def] using
      c.tendsto.comp (right.prodMk_nhds (tendsto_const_nhds (x := (0:ℝ))))
  obtain ⟨x, hx, small⟩ := ((eventually_mem_nhdsWithin.and
    (lim.eventually (gt_mem_nhds zero_lt_one)))).exists
  have pos : 0 < x := hx
  have eq : quotient α h (x,0) = 1 := by
    simp only [quotient, h, Real.dist_eq, sub_zero, abs_zero, Real.zero_rpow ha.ne',
      smul_eq_mul, inv_mul_cancel₀ (Real.rpow_pos_of_pos (abs_pos.mpr pos.ne') α).ne']
  exact (not_lt_of_ge eq.ge) small

end Kahler.Little
