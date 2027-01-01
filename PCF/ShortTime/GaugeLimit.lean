module

public import PCF.ShortTime.GaugePath
public import PCF.Stability.StabilityLimit
public import PCF.Linearization.Trajectory

/-! # The scalar shift at infinity

The pressures must agree at the limit. Local differentiability there and
continuity along the initial segment suffice to transfer a strong rate to
the integrated pressure difference, without reducing its exponent.
-/
@[expose] public section
namespace PCF.ParabolicTheory
open Set Filter
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {u : ℝ → E} {l : E} {δ : ℝ}

namespace Stability

/-- Choose the limit by completeness, even when no subsequential
limit is given. The exact coefficient of the integrated tail is C/δ. -/
theorem limit_of_exp_deriv {f v : ℝ → ℝ} {C : ℝ} (hd : 0 < δ) (hc : 0 ≤ C)
    (deriv : ∀ t, 0 ≤ t → HasDerivWithinAt f (v t) (Ici 0) t)
    (cap : ∀ t, 0 ≤ t → |v t| ≤ C * Real.exp (-δ*t)) :
    ∃ k : ℝ, ∀ t, 0 ≤ t → |f t - k| ≤ C/δ * Real.exp (-δ*t) := by
  have bound (t : ℝ) (ht : 0 ≤ t) (s : ℝ) (hs : t ≤ s) :
      |f s - f t| ≤ C/δ * Real.exp (-δ*t) := by
    simpa only [sub_zero] using displacement (v := v) (f := f) hd hc ht hs
      (fun _ h => (deriv _ h).continuousWithinAt)
      (fun _ h => (deriv _ h.le).hasDerivAt (Ici_mem_nhds h))
      (fun x h => by simpa only [sub_zero] using cap x h.le)
  have cauchy : CauchySeq f := by
    refine Metric.cauchySeq_iff'.mpr fun ε he => ?_
    have lim := (decay_limit hd 0).const_mul (C/δ)
    simp only [sub_zero, mul_zero] at lim
    obtain ⟨t,ht,small⟩ := ((eventually_ge_atTop 0).and (lim.eventually (gt_mem_nhds he))).exists
    refine ⟨t,fun s hs => ?_⟩
    rw [Real.dist_eq]
    exact (bound t ht s hs).trans_lt small
  obtain ⟨k,hk⟩ := cauchySeq_tendsto_of_complete cauchy
  refine ⟨k,fun t ht => ?_⟩
  rw [abs_sub_comm]
  exact le_of_tendsto ((hk.sub_const (f t)).abs) ((eventually_ge_atTop t).mono (bound t ht))

/-- An observable vanishing at the limiting state inherits the same
rate if it is C¹ there and continuous along the whole given path. -/
theorem rate_of_observable {p : E → ℝ} (hd : 0 < δ)
    (reg : ContDiffAt ℝ 1 p l) (zero : p l = 0)
    (cont : ContinuousOn (p ∘ u) (Ici 0))
    (rate : ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, 1 ≤ t → ‖u t - l‖ ≤ B * Real.exp (-δ*t)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → |p (u t)| ≤ C * Real.exp (-δ*t) := by
  obtain ⟨B,hB,bound⟩ := rate
  have lim : Tendsto u atTop (𝓝 l) := by
    have tail := (decay_limit hd 0).const_mul B
    simp only [sub_zero,mul_zero] at tail
    exact tendsto_iff_norm_sub_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tail
        (Eventually.of_forall fun _ => norm_nonneg _) ((eventually_ge_atTop 1).mono bound))
  obtain ⟨L,U,hU,lip⟩ := reg.exists_lipschitzOnWith
  obtain ⟨s,inside⟩ := eventually_atTop.1 ((eventually_ge_atTop 1).and (lim.eventually hU))
  have start : 0 ≤ s := zero_le_one.trans (inside s le_rfl).1
  obtain ⟨M,first⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (cont.mono (show Icc 0 s ⊆ Ici 0 from Icc_subset_Ici_self))
  have nn := (norm_nonneg _).trans (first 0 (left_mem_Icc.mpr start))
  apply Estimates.extend_rate (f := fun x => |p (u x)|) (s := s) (C := L*B) hd nn
  · exact fun x hx h => by simpa only [Function.comp_apply,Real.norm_eq_abs] using first x ⟨hx,h⟩
  intro t ht
  obtain ⟨late,near⟩ := inside t ht
  have bi := lipschitzOnWith_iff_norm_sub_le.mp lip near (mem_of_mem_nhds hU)
  rw [zero,sub_zero,Real.norm_eq_abs] at bi
  rw [mul_assoc]
  exact bi.trans (mul_le_mul_of_nonneg_left ((bound t late).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (sub_le_self _ start) (neg_nonpos.mpr hd.le))) hB)) L.coe_nonneg)

end Stability

namespace ChangeGauge
variable {G J : Operator E F} (d : ChangeGauge G J)

/-- The pointwise difference of the two pressures tends to zero.
The derivative bounds on the pressures are used solely at the limit. -/
theorem correction_rate (s : G.Solution u (Ici 0))
    (g : ContDiffAt ℝ 1 G.P l) (j : ContDiffAt ℝ 1 J.P l) (eq : G.P l = J.P l)
    (hd : 0 < δ)
    (rate : ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, 1 ≤ t → ‖u t - l‖ ≤ B * Real.exp (-δ*t)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → |d.correction (u t)| ≤ C * Real.exp (-δ*t) := by
  have cj : ContinuousOn J.P G.U := d.domain ▸ d.target.continuous
  exact Stability.rate_of_observable (p := d.correction) hd
    (d.read.contDiff.contDiffAt.comp l (g.sub j)) (by simp [correction,eq])
    ((d.read.continuous.comp_continuousOn (d.source.continuous.sub cj)).comp s.cont s.adm) rate

/-- The additive constant at infinity is determined by the entire solution.
Both gauges have the same initial value, even when this constant is nonzero. -/
theorem scalar_limit (s : G.Solution u (Ici 0)) (g : G.Theory) (j : J.Theory)
    (hl : l ∈ G.U) (eq : G.P l = J.P l) (hd : 0 < δ)
    (rate : ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, 1 ≤ t → ‖u t - l‖ ≤ B * Real.exp (-δ*t)) :
    ∃ k C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t →
      |Energy.total (d.correction ∘ u) t - k| ≤ C * Real.exp (-δ*t) := by
  have hj : l ∈ J.U := d.domain.symm ▸ hl
  obtain ⟨C,hC,cap⟩ := d.correction_rate s
    ((g.pressure.contDiffAt (g.op.mem_nhds hl)).of_le (by simp))
    ((j.pressure.contDiffAt (j.op.mem_nhds hj)).of_le (by simp)) eq hd rate
  obtain ⟨k,hk⟩ := Stability.limit_of_exp_deriv hd hC (fun _ ht => d.scalar_deriv s ht) cap
  exact ⟨k,C/δ,div_nonneg hC hd.le,hk⟩

/-- Use the very same scalar k for the adjusted strong coordinate. -/
theorem adjust_bound {k C B t : ℝ}
    (rate : ‖u t - l‖ ≤ B * Real.exp (-δ*t))
    (shift : |Energy.total (d.correction ∘ u) t - k| ≤ C * Real.exp (-δ*t)) :
    ‖d.adjust u t - (l + k • d.one)‖ ≤ (B + ‖d.one‖ * C) * Real.exp (-δ*t) := by
  rw [adjust,add_sub_add_comm,← sub_smul,add_mul,mul_assoc]
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs,mul_comm _ ‖d.one‖]
  exact add_le_add rate (mul_le_mul_of_nonneg_left shift (norm_nonneg _))

theorem adjust_limit (s : G.Solution u (Ici 0)) (g : G.Theory) (j : J.Theory)
    (hl : l ∈ G.U) (eq : G.P l = J.P l) (hd : 0 < δ)
    (rate : ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, 1 ≤ t → ‖u t - l‖ ≤ B * Real.exp (-δ*t)) :
    ∃ k C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t →
      ‖d.adjust u t - (l + k • d.one)‖ ≤ C * Real.exp (-δ*t) := by
  obtain ⟨k,C,hC,hk⟩ := d.scalar_limit s g j hl eq hd rate
  obtain ⟨B,hB,cap⟩ := rate
  exact ⟨k,B+‖d.one‖*C,add_nonneg hB (mul_nonneg (norm_nonneg _) hC),
    fun t ht => d.adjust_bound (cap t ht) (hk t (zero_le_one.trans ht))⟩

end ChangeGauge
end PCF.ParabolicTheory
