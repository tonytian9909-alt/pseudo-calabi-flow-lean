module

public import Kahler.PathDistance.D1Path
public import Kahler.PathDistance.D1Reparam
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Joining smooth paths with constant end pieces

Use a single scalar potential near the join. The two paths can use
different local representatives there. Lengths are compared on the
open half intervals, so their calculation never requires equating
the two choices of representative at the joining time.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential.DarvasPath
open MeasureTheory Set Filter
open scoped Topology ContDiff

variable {I κ X : Type*} [Fintype I] [DecidableEq I] [Fintype κ]
  [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {a : ComplexCover I κ X} {b : a.Potential} {ν : Measure (I → ℂ)} [ν.IsAddHaarMeasure]

/-- On an interval traversing a whole piece at constant positive
rate, the time factor cancels the factor in the tangent norm. -/
theorem length_piece (q p : b.DarvasPath ν) {l r c d : ℝ}
    (hl : 0 ≤ l) (hr : r ≤ 1) (lt : l < r) (hc : 0 < c)
    (start : c * l - d = 0) (finish : c * r - d = 1)
    (pot : ∀ t ∈ Ioo l r, q.φ t = p.φ (c * t - d))
    (met : ∀ t ∈ Ioo l r, q.u t = p.u (c * t - d)) :
    (∫ t in l..r, q.tangentNorm t) = p.length := by
  calc
    _ = ∫ t in l..r, c * p.tangentNorm (c * t - d) := by
      apply intervalIntegral.integral_congr_Ioo_of_le lt.le
      intro t ht
      have ct : c * t - d ∈ Ioo (0:ℝ) 1 :=
        ⟨start ▸ sub_lt_sub_right (mul_lt_mul_of_pos_left ht.1 hc) d,
          finish ▸ sub_lt_sub_right (mul_lt_mul_of_pos_left ht.2 hc) d⟩
      have tq : t ∈ Ioo (0:ℝ) 1 := ⟨hl.trans_lt ht.1,ht.2.trans_le hr⟩
      have vel (x : X) : q.velocity t x = c * p.velocity (c * t - d) x := by
        have e : HasDerivAt (fun s : ℝ => c * s - d) c t := by
          simpa only [mul_one] using ((hasDerivAt_id' t).const_mul c).sub_const d
        have f := (p.deriv _ (Ioo_subset_Icc_self ct) x).hasDerivAt (Icc_mem_nhds ct.1 ct.2)
        rw [mul_comm c (p.velocity _ x)]
        apply ((q.deriv t (Ioo_subset_Icc_self tq) x).hasDerivAt (Icc_mem_nhds tq.1 tq.2)).unique
        refine (f.comp t e).congr_of_eventuallyEq ?_
        filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
        exact congrFun (pot s hs) x
      simp only [met t ht,vel,abs_mul,abs_of_pos hc,integral_const_mul,tangentNorm]
    _ = p.length := by
      rw [intervalIntegral.integral_const_mul, ← smul_eq_mul,
        intervalIntegral.smul_integral_comp_mul_sub,start,finish]
      rfl

/-- Joint smoothness can be checked using a different smooth path
and a different time change on each relative time neighbourhood. -/
theorem smooth_of_local {φ : ℝ → X → ℝ}
    (charts : ∀ t ∈ Icc (0:ℝ) 1, ∃ (p : b.DarvasPath ν) (τ : ℝ → ℝ), ContDiff ℝ ∞ τ ∧
      ∀ᶠ s in 𝓝[Icc (0:ℝ) 1] t, τ s ∈ Icc (0:ℝ) 1 ∧ φ s = p.φ (τ s)) (i : κ) :
    ContDiffOn ℝ ∞ (fun z : ℝ × (I → ℂ) => φ z.1 (a.e i z.2))
      (Icc (0:ℝ) 1 ×ˢ (a.e i).source) := by
  rintro ⟨t,y⟩ ⟨ht,hy⟩
  obtain ⟨p,τ,reg,loc⟩ := charts t ht
  let D := Icc (0:ℝ) 1 ×ˢ (a.e i).source
  let F (z : ℝ × (I → ℂ)) := (τ z.1,z.2)
  have shift : ContDiff ℝ ∞ F := (reg.comp contDiff_fst).prodMk contDiff_snd
  have near : Tendsto Prod.fst (𝓝[D] (t,y)) (𝓝[Icc (0:ℝ) 1] t) :=
    continuousWithinAt_fst.tendsto_nhdsWithin (fun _ hz => hz.1)
  have mem : F (t,y) ∈ D := ⟨(loc.self_of_nhdsWithin ht).1,hy⟩
  refine ((p.smooth i _ mem).comp_of_preimage_mem_nhdsWithin (t,y)
    shift.contDiffAt.contDiffWithinAt ?_).congr_of_eventuallyEq_of_mem ?_ ⟨ht,hy⟩
  · filter_upwards [near.eventually loc,self_mem_nhdsWithin] with z hz h
    exact ⟨hz.1,h.2⟩
  · filter_upwards [near.eventually loc] with z hz
    exact congrFun hz.2 (a.e i z.2)

variable [CompactSpace X] [Nonempty X]

/-- The scalar path is constant around the junction even if its
chosen local potential changes there. -/
theorem splice (p q : b.DarvasPath ν) (meet : p.φ 1 = q.φ 0)
    (hp : ∀ᶠ t in 𝓝 1, p.φ t = p.φ 1) (hq : ∀ᶠ t in 𝓝 0, q.φ t = q.φ 0) :
    ∃ z : b.DarvasPath ν, z.φ 0 = p.φ 0 ∧ z.φ 1 = q.φ 1 ∧ z.length = p.length + q.length := by
  let φ (s : ℝ) := if s ≤ 1/2 then p.φ (2*s) else q.φ (2*s-1)
  let u (s : ℝ) := if s ≤ 1/2 then p.u (2*s) else q.u (2*s-1)
  have left {s : ℝ} (hs : s ∈ Icc 0 1) (e : s ≤ 1/2) : 2*s ∈ Icc (0:ℝ) 1 :=
    ⟨mul_nonneg zero_le_two hs.1,by linarith only [e]⟩
  have right {s : ℝ} (hs : s ∈ Icc 0 1) (e : 1/2 < s) : 2*s-1 ∈ Icc (0:ℝ) 1 :=
    ⟨by linarith only [e],by linarith only [hs.2]⟩
  have rep (s : ℝ) (hs : s ∈ Icc 0 1) : b.Represents (u s) (φ s) := by
    by_cases e : s ≤ 1/2
    · simpa only [u,φ,ite_eq_left e] using p.rep _ (left hs e)
    simpa only [u,φ,ite_eq_right e] using q.rep _ (right hs (lt_of_not_ge e))
  have charts (t : ℝ) (_ : t ∈ Icc 0 1) :
      ∃ (v : b.DarvasPath ν) (τ : ℝ → ℝ), ContDiff ℝ ∞ τ ∧
        ∀ᶠ s in 𝓝[Icc (0:ℝ) 1] t, τ s ∈ Icc (0:ℝ) 1 ∧ φ s = v.φ (τ s) := by
    rcases lt_trichotomy t (1/2) with e|rfl|e
    · refine ⟨p,fun s => 2*s,contDiff_const.mul contDiff_id,?_⟩
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds e)] with s hs he
      exact ⟨left hs he.le,ite_eq_left he.le⟩
    · refine ⟨p,fun _ => 1,contDiff_const,?_⟩
      have L : Tendsto (fun s : ℝ => 2*s) (𝓝 (1/2)) (𝓝 1) := by
        simpa using! (continuous_const.mul continuous_id : Continuous (fun s : ℝ => 2*s)).tendsto (1/2)
      have R : Tendsto (fun s : ℝ => 2*s-1) (𝓝 (1/2)) (𝓝 0) := by
        simpa using! L.sub_const 1
      filter_upwards [(L.eventually hp).filter_mono nhdsWithin_le_nhds,
        (R.eventually hq).filter_mono nhdsWithin_le_nhds] with s h₁ h₂
      refine ⟨right_mem_Icc.mpr zero_le_one,?_⟩
      unfold φ
      split
      · exact h₁
      exact h₂.trans meet.symm
    · refine ⟨q,fun s => 2*s-1,(contDiff_const.mul contDiff_id).sub contDiff_const,?_⟩
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds e)] with s hs he
      exact ⟨right hs he,ite_eq_right he.not_ge⟩
  let z := of_smooth b ν φ u rep (smooth_of_local charts)
  refine ⟨z,?_,?_,?_⟩
  · change φ 0 = _
    norm_num [φ]
  · change φ 1 = _
    norm_num [φ]
  have l := z.length_piece p (c := 2) (d := 0) (l := 0) (r := 1/2)
    le_rfl (by norm_num) (by norm_num) zero_lt_two (by norm_num) (by norm_num)
    (fun _ h => by simp only [z,of_smooth,φ,ite_eq_left h.2.le,sub_zero])
    (fun _ h => by simp only [z,of_smooth,u,ite_eq_left h.2.le,sub_zero])
  have r := z.length_piece q (c := 2) (d := 1) (l := 1/2) (r := 1)
    (by norm_num) le_rfl (by norm_num) zero_lt_two (by norm_num) (by norm_num)
    (fun _ h => ite_eq_right h.1.not_ge) (fun _ h => ite_eq_right h.1.not_ge)
  have mid : (1/2 : ℝ) ∈ uIcc 0 1 := by norm_num
  rw [← l,← r]
  exact (intervalIntegral.integral_add_adjacent_intervals
    (z.integrable.mono_set (uIcc_subset_uIcc left_mem_uIcc mid))
    (z.integrable.mono_set (uIcc_subset_uIcc mid right_mem_uIcc))).symm

end Kahler.ComplexCover.Potential.DarvasPath
