module

public import Kahler.PathDistance.MabuchiReparam
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.NormNum

/-! # Smooth joining on the zero-energy slice

Traverse the two paths on disjoint halves of the interval using smooth
nondecreasing changes of time. Their sum minus the common potential is
jointly smooth, and equals exactly one of the two paths at each time.
This avoids differentiating a chosen family of local representatives
across the join.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential.DarvasPath
open MeasureTheory Set Filter
open scoped Topology ContDiff

variable {I κ X : Type*} [Fintype I] [DecidableEq I] [MetricSpace X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover I κ X} {b : a.Potential} {ν : Measure (I → ℂ)} [ν.IsAddHaarMeasure]

private theorem smooth_clock {l r : ℝ} (lt : l < r) :
    ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ Monotone ρ ∧
      (∀ t, ρ t ∈ Icc (0:ℝ) 1) ∧ (∀ t ≤ l, ρ t = 0) ∧ ∀ t ≥ r, ρ t = 1 := by
  have pos := sub_pos.mpr lt
  refine ⟨fun t => Real.smoothTransition ((t - l) / (r - l)),?_,?_,?_,?_,?_⟩
  · exact Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  · exact fun _ _ h => Real.smoothTransition.monotone
      (div_le_div_of_nonneg_right (sub_le_sub_right h _) pos.le)
  · exact fun _ => ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  · exact fun _ ht => Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) pos.le)
  · exact fun _ ht => Real.smoothTransition.one_of_one_le
      ((one_le_div pos).mpr (sub_le_sub_right ht _))

theorem flat_zero (p : b.DarvasPath ν) (hp : p.LevelZero) :
    ∃ q : b.DarvasPath ν, q.φ 0 = p.φ 0 ∧ q.φ 1 = p.φ 1 ∧
      q.mabuchiLength = p.mabuchiLength ∧ q.LevelZero ∧
      (∀ᶠ t in 𝓝 0, q.φ t = q.φ 0) ∧ (∀ᶠ t in 𝓝 1, q.φ t = q.φ 1) := by
  obtain ⟨ρ,reg,mono,img,left,right⟩ :=
    smooth_clock (show (1:ℝ)/4 < 3/4 by norm_num)
  have image : MapsTo ρ (Icc 0 1) (Icc 0 1) := fun t _ => img t
  have lo := left 0 (by norm_num)
  have hi := right 1 (by norm_num)
  obtain ⟨q,e,m,_⟩ := p.reparam reg image
  refine ⟨q,by simp [e,lo],by simp [e,hi],?_,fun t ht => ?_,?_,?_⟩
  · exact q.mabuchiLength_piece p le_rfl le_rfl zero_lt_one reg mono image lo hi
      (fun t _ => congrFun e t) (fun t _ => congrFun m t)
  · rw [energy,e,m]
    exact hp _ (img t)
  · filter_upwards [gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num)] with t ht
    simp [e,left t ht.le,lo]
  · filter_upwards [lt_mem_nhds (show (3:ℝ)/4 < 1 by norm_num)] with t ht
    simp [e,right t ht.le,hi]

theorem append_zero (p q : b.DarvasPath ν) (hp : p.LevelZero) (hq : q.LevelZero)
    (meet : p.φ 1 = q.φ 0) :
    ∃ z : b.DarvasPath ν, z.φ 0 = p.φ 0 ∧ z.φ 1 = q.φ 1 ∧
      z.mabuchiLength = p.mabuchiLength + q.mabuchiLength ∧ z.LevelZero := by
  obtain ⟨ρ,f,mf,F,f₀,f₁⟩ := smooth_clock (show (0:ℝ) < 1/2 by norm_num)
  obtain ⟨σ,g,mg,G,g₀,g₁⟩ := smooth_clock (show (1:ℝ)/2 < 1 by norm_num)
  have rf : MapsTo ρ (Icc 0 1) (Icc 0 1) := fun t _ => F t
  have rg : MapsTo σ (Icc 0 1) (Icc 0 1) := fun t _ => G t
  obtain ⟨P,eP,_,_⟩ := p.reparam f rf
  obtain ⟨Q,eQ,_,_⟩ := q.reparam g rg
  let φ := fun t => P.φ t + Q.φ t - q.φ 0
  let u := fun t => if t ≤ 1/2 then p.u (ρ t) else q.u (σ t)
  have left (t : ℝ) (ht : t ≤ 1/2) : φ t = p.φ (ρ t) := by
    simp [φ,eP,eQ,g₀ t ht]
  have right (t : ℝ) (ht : 1/2 ≤ t) : φ t = q.φ (σ t) := by
    simp [φ,eP,eQ,f₁ t ht,meet]
  have reg (i : κ) : ContDiffOn ℝ ∞ (fun z : ℝ × (I → ℂ) => φ z.1 (a.e i z.2))
      (Icc (0:ℝ) 1 ×ˢ (a.e i).source) :=
    ((P.smooth i).add (Q.smooth i)).sub
      (((q.point (left_mem_Icc.mpr zero_le_one)).1 i).comp contDiffOn_snd fun _ hz => hz.2)
  have rep (t : ℝ) (_ : t ∈ Icc 0 1) : b.Represents (u t) (φ t) := by
    by_cases h : t ≤ 1/2
    · rw [left t h,show u t = p.u (ρ t) from ite_eq_left h]
      exact p.rep _ (F t)
    · rw [right t (le_of_not_ge h),show u t = q.u (σ t) from ite_eq_right h]
      exact q.rep _ (G t)
  let z := of_smooth b ν φ u rep reg
  refine ⟨z,?_,?_,?_,?_⟩
  · exact (left 0 (by norm_num)).trans (congrArg p.φ (f₀ 0 le_rfl))
  · exact (right 1 (by norm_num)).trans (congrArg q.φ (g₁ 1 le_rfl))
  · have l := z.mabuchiLength_piece p le_rfl (by norm_num) (by norm_num) f mf rf
      (f₀ 0 le_rfl) (f₁ (1/2) le_rfl) (fun t h => left t h.2.le) (fun _ h => ite_eq_left h.2.le)
    have r := z.mabuchiLength_piece q (by norm_num) le_rfl (by norm_num) g mg rg
      (g₀ (1/2) le_rfl) (g₁ 1 le_rfl) (fun t h => right t h.1.le) (fun _ h => ite_eq_right h.1.not_ge)
    have mid : (1/2 : ℝ) ∈ uIcc 0 1 := by norm_num
    have int : IntervalIntegrable z.mabuchiSpeed MeasureTheory.volume 0 1 :=
      z.continuous_mabuchiSpeed.intervalIntegrable_of_Icc zero_le_one
    rw [← l,← r]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (int.mono_set (uIcc_subset_uIcc left_mem_uIcc mid))
      (int.mono_set (uIcc_subset_uIcc mid right_mem_uIcc))).symm
  · intro t _
    change b.aubinMabuchi ν (u t) (φ t) = 0
    by_cases h : t ≤ 1/2
    · rw [left t h,show u t = p.u (ρ t) from ite_eq_left h]
      exact hp _ (F t)
    · rw [right t (le_of_not_ge h),show u t = q.u (σ t) from ite_eq_right h]
      exact hq _ (G t)

end Kahler.ComplexCover.Potential.DarvasPath
