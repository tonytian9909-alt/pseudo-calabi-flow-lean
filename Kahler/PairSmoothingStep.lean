module

public import Kahler.SubmeanRegularization
import Kahler.Pluripotential.PlurisubharmonicMax
import Kahler.SublevelComponent
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic.Linarith

/-! # Simultaneous smoothing of ordered submean functions

First use a common ball average, then one nonnegative mollifier.
A compact set containing the disagreement is enlarged twice, before
any shifts. In particular the smoothed functions agree on a prescribed
collar, even when the original functions are discontinuous.
-/
@[expose] public section
noncomputable section
namespace Kahler
open MeasureTheory Metric Set Filter
open scoped ContDiff Topology

namespace PairSmoothing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {u v : E → ℝ} {K H L D : Set E}
  (ν : Measure E) [ν.IsAddHaarMeasure]

private def mean (r : ℝ) (u : E → ℝ) (x : E) : ℝ :=
  ⨍ y in closedBall (0:E) r, u (x-y) ∂ν

private theorem mean_integrable (r : ℝ) (mu : Measurable u)
    (bd : ∀ x, u x ∈ Icc (0:ℝ) 1) (x : E) :
    IntegrableOn (fun z => u (x-z)) (closedBall (0:E) r) ν := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  exact IntegrableOn.of_bound measure_closedBall_lt_top
      (mu.comp ((continuous_const.sub continuous_id).measurable)).aestronglyMeasurable
      1 (ae_of_all _ fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (bd _).1]; exact (bd _).2)

private theorem mean_le {r : ℝ} (hr : 0 < r) (mu : Measurable u)
    (bd : ∀ x, u x ∈ Icc (0:ℝ) 1) (x : E) :
    ∃ y ∈ closedBall x r, mean ν r u x ≤ u y := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have int := mean_integrable ν r mu bd x
  obtain ⟨z,hz,cap⟩ := exists_setAverage_le (measure_closedBall_pos ν 0 hr).ne'
    measure_closedBall_lt_top.ne int
  refine ⟨x-z,?_,cap⟩
  rw [mem_closedBall_iff_norm,sub_sub_cancel_left,norm_neg]
  exact mem_closedBall_zero_iff.mp hz

private theorem mean_mono (r : ℝ) (mv : Measurable v) (bu : ∀ x, u x ∈ Icc (0:ℝ) 1)
    (bv : ∀ x, v x ∈ Icc (0:ℝ) 1) (le : u ≤ v) : mean ν r u ≤ mean ν r v := by
  intro x
  have int := mean_integrable ν r mv bv x
  simp only [mean,setAverage_eq,smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (integral_mono_of_nonneg
    (ae_of_all _ fun z => (bu (x-z)).1) int (ae_of_all _ fun z => le (x-z)))
    (inv_nonneg.mpr measureReal_nonneg)

omit [NormedSpace ℂ E] [FiniteDimensional ℂ E] [ν.IsAddHaarMeasure] in
private theorem mean_eq (r : ℝ) (eq : ∀ x ∉ K, u x = v x) :
    ∀ x ∉ cthickening r K, mean ν r u x = mean ν r v x := by
  intro x hx
  apply setAverage_congr_fun measurableSet_closedBall
  refine ae_of_all _ fun y hy => eq _ fun mem => hx ?_
  apply mem_cthickening_of_dist_le x (x-y) r K mem
  rw [dist_comm,dist_eq_norm,sub_sub_cancel_left,norm_neg]
  exact mem_closedBall_zero_iff.mp hy

section
variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℂ E] in
private theorem smooth_mono (b : ContDiffBump (0:E)) (cu : Continuous u)
    (cv : Continuous v) (le : u ≤ v) :
    Mollify.smooth ν b u ≤ Mollify.smooth ν b v := by
  intro x
  rw [Mollify.smooth_eq_average,Mollify.smooth_eq_average]
  exact integral_mono (Mollify.integrable_translate ν b cu.locallyIntegrable x)
    (Mollify.integrable_translate ν b cv.locallyIntegrable x) fun y => le (x-y.val)

omit [FiniteDimensional ℂ E] in
private theorem smooth_eq (b : ContDiffBump (0:E)) (eq : ∀ x ∉ K, u x = v x) :
    ∀ x ∉ cthickening b.rOut K, Mollify.smooth ν b u x = Mollify.smooth ν b v x := by
  intro x hx
  rw [Mollify.smooth_eq_average,Mollify.smooth_eq_average]
  refine integral_congr_ae (ae_of_all _ fun y => eq _ fun mem => hx ?_)
  apply mem_cthickening_of_dist_le x (x-y.val) _ K mem
  rw [dist_comm,dist_eq_norm,sub_sub_cancel_left,norm_neg]
  exact mem_closedBall_zero_iff.mp y.property

omit [FiniteDimensional ℂ E] in
private theorem smooth_close (cu : Continuous u) (bu : ∀ x, u x ∈ Icc (0:ℝ) 1)
    (pu : CircleSubmeanOn D u) (op : IsOpen D) (cl : IsCompact L) (ld : L ⊆ D)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ s : ℝ, 0 < s ∧ ∀ b : ContDiffBump (0:E), b.rOut ≤ s →
      ContDiff ℝ ∞ (Mollify.smooth ν b u) ∧
      ContinuousPSHOn (interior L) (Mollify.smooth ν b u) ∧
      ∀ x ∈ L, |Mollify.smooth ν b u x - u x| ≤ δ := by
  obtain ⟨r,hr,fit⟩ := cl.exists_cthickening_subset_open op ld
  obtain ⟨t,ht,bound⟩ := Metric.uniformContinuousOn_iff.mp
    ((cl.cthickening (r := r)).uniformContinuousOn_of_continuous cu.continuousOn) δ hd
  refine ⟨min r t,lt_min hr ht,fun b hb => ?_⟩
  have sm : ContDiff ℝ ∞ (Mollify.smooth ν b u) :=
    b.hasCompactSupport_normed.contDiff_convolution_left _ b.contDiff_normed cu.locallyIntegrable
  have room (x) (hx : x ∈ L) : closedBall x b.rOut ⊆ cthickening r L :=
    (closedBall_subset_closedBall (hb.trans (min_le_left _ _))).trans
      (closedBall_subset_cthickening hx r)
  refine ⟨sm,CircleSubmeanOn.psh ?_ sm.continuous.continuousOn,fun x hx => ?_⟩
  · simp_rw [show Mollify.smooth ν b u = _ from funext (Mollify.smooth_eq_average ν b u)]
    refine pu.average cu.measurable bu measurable_subtypeVal ?_
    intro y x hx
    refine fit (room x (interior_subset hx) ?_)
    rw [mem_closedBall_iff_norm,sub_sub_cancel_left,norm_neg]
    exact mem_closedBall_zero_iff.mp y.property
  · rw [← Real.dist_eq]
    exact b.dist_normed_convolution_le cu.aestronglyMeasurable
      (fun y hy => (bound y (room x hx (ball_subset_closedBall hy)) x
        (room x hx (mem_closedBall_self b.rOut_pos.le))
        ((mem_ball.mp hy).trans_le (hb.trans (min_le_right _ _)))).le)

end

/-- A pointwise majorant controlled from above by values of the
original function on a small ball. The bound is additive. -/
structure Step (L : Set E) (ε : ℝ) (u f : E → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  psh : ContinuousPSHOn (interior L) f
  strict : ∀ x ∈ L, u x < f x
  near : ∀ x ∈ L, ∃ y ∈ closedBall x ε, f x ≤ u y + ε

private theorem step_of_close {r ε : ℝ} {g : E → ℝ}
    (hr : 0 < r) (he : 0 < ε) (re : r ≤ ε)
    (mu : Measurable u) (bu : ∀ x, u x ∈ Icc (0:ℝ) 1) (pu : CircleSubmeanOn D u)
    (room : ∀ x ∈ L, closedBall x r ⊆ D)
    (sm : ContDiff ℝ ∞ g) (p : ContinuousPSHOn (interior L) g)
    (close : ∀ x ∈ L, |g x - mean ν r u x| ≤ ε/4) :
    Step L ε u (fun x => g x + ε/2) := by
  refine ⟨sm.add contDiff_const,?_,?_,?_⟩
  · simpa only [sub_neg_eq_add] using p.sub_const (-(ε/2))
  · intro x hx
    have lo : u x ≤ mean ν r u x := pu.le_ball_mean ν mu bu hr (room x hx)
    linarith only [lo,(abs_le.mp (close x hx)).1,he]
  intro x hx
  obtain ⟨y,hy,bound⟩ := mean_le ν hr mu bu x
  exact ⟨y,closedBall_subset_closedBall re hy,by
    linarith only [bound,(abs_le.mp (close x hx)).2,he]⟩

include ν in
/-- The double convolution uses the same radii and shift for both
members. Only the first radius controls the upper approximation error.
Both radii contribute to the size of the disagreement set. -/
theorem simultaneous_step
    (op : IsOpen D) (ck : IsCompact K) (ch : IsClosed H) (cl : IsCompact L)
    (kh : K ⊆ interior H) (ld : L ⊆ D)
    (mu : Measurable u) (bu : ∀ x, u x ∈ Icc (0:ℝ) 1) (pu : CircleSubmeanOn D u)
    (mv : Measurable v) (bv : ∀ x, v x ∈ Icc (0:ℝ) 1) (pv : CircleSubmeanOn D v)
    (le : u ≤ v) (eq : ∀ x ∉ K, u x = v x) {ε : ℝ} (he : 0 < ε) :
    ∃ f g : E → ℝ, Step L ε u f ∧ Step L ε v g ∧ f ≤ g ∧ tsupport (g - f) ⊆ H := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  obtain ⟨Q,cq,lq,qd⟩ := exists_compact_between cl op ld
  obtain ⟨a,ha,outer⟩ := cq.exists_cthickening_subset_open op qd
  obtain ⟨d,hd,first⟩ := ck.exists_cthickening_subset_open isOpen_interior kh
  let r := min a (min d ε)
  have hr : 0 < r := lt_min ha (lt_min hd he)
  have rd : r ≤ d := (min_le_right _ _).trans (min_le_left _ _)
  have re : r ≤ ε := (min_le_right _ _).trans (min_le_right _ _)
  have inside (x) (hx : x ∈ interior Q) : closedBall x r ⊆ D :=
    (closedBall_subset_closedBall (min_le_left a _)).trans
      ((closedBall_subset_cthickening (interior_subset hx) a).trans outer)
  have room (x) (hx : x ∈ L) := inside x (lq hx)
  have unit {w : E → ℝ} (mw : Measurable w) (bw : ∀ x, w x ∈ Icc (0:ℝ) 1) (x) :
      mean ν r w x ∈ Icc (0:ℝ) 1 := by
    obtain ⟨y,_,bound⟩ := mean_le ν hr mw bw x
    exact ⟨average_nonneg (fun z => (bw (x-z)).1),bound.trans (bw y).2⟩
  have cu : Continuous (mean ν r u) := continuous_ball_mean ν mu bu hr
  have cv : Continuous (mean ν r v) := continuous_ball_mean ν mv bv hr
  have pos : 0 < ε/4 := div_pos he (by norm_num)
  obtain ⟨s,hs,small⟩ := (ck.cthickening (r := r)).exists_cthickening_subset_open
    isOpen_interior ((cthickening_mono rd K).trans first)
  obtain ⟨i,hi,f⟩ := smooth_close ν cu (unit mu bu) (pu.ball_mean mu bu ν hr inside)
    isOpen_interior cl lq pos
  obtain ⟨j,hj,g⟩ := smooth_close ν cv (unit mv bv) (pv.ball_mean mv bv ν hr inside)
    isOpen_interior cl lq pos
  have hp := lt_min hs (lt_min hi hj)
  let b : ContDiffBump (0:E) := ⟨_,_,half_pos hp,half_lt_self hp⟩
  have bij : b.rOut ≤ min i j := min_le_right _ _
  obtain ⟨sf,pf,cf⟩ := f b (bij.trans (min_le_left _ _))
  obtain ⟨sg,pg,cg⟩ := g b (bij.trans (min_le_right _ _))
  refine ⟨_,_,step_of_close ν hr he re mu bu pu room sf pf cf,
    step_of_close ν hr he re mv bv pv room sg pg cg,?_,closure_minimal ?_ ch⟩
  · intro x
    exact add_le_add_left (smooth_mono ν b cu cv (mean_mono ν r mv bu bv le) x) _
  intro x hx
  by_contra hn
  have away : x ∉ cthickening b.rOut (cthickening r K) :=
    fun m => hn (interior_subset (small ((cthickening_mono (min_le_left s (min i j)) _) m)))
  apply hx
  rw [Pi.sub_apply,smooth_eq ν b (mean_eq ν r eq) x away,sub_self]

end PairSmoothing
end Kahler
