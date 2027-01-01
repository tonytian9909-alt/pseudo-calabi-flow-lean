module

public import Kahler.SpatialLift
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Abel

/-! # Joint regularity up to the ends of a time interval

First combine a time derivative within the interval with a continuous
spatial derivative. To exchange the two derivatives, integrate in time
and then differentiate under the integral in an open spatial chart.
All higher orders follow by applying these two steps to each fixed
direction. No extension in time is required.
-/
@[expose] public section
namespace Kahler
open Set Filter Function Asymptotics MeasureTheory Metric
open scoped Topology ContDiff

variable {W B : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  {D : Set W} {f g : ℝ → W → B} {s : Set ℝ} {a b t : ℝ} {x : W}

namespace SmoothPathGerms

section Topological
variable {A : Type*} [TopologicalSpace A] {s : Set A} [CompactSpace s] {f : A → W → B}

theorem continuousOn [T2Space A] (h : SmoothPathGerms f s D) :
    ContinuousOn (uncurry f) (s ×ˢ D) := by
  change ContinuousOn (fun z : A × W => f z.1 z.2) (s ×ˢ D)
  simpa only [iteratedFDeriv_zero_apply] using
    h.continuousOn_iteratedFDeriv_apply (0 : Fin 0 → W)

theorem map {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : SmoothPathGerms f s D) (L : B →L[ℝ] F) :
    SmoothPathGerms (fun r => L ∘ f r) s D := by
  intro y hy
  obtain ⟨w,reg,eq⟩ := h y hy
  let M := L.compLeftContinuous ℝ ↥s
  refine ⟨M ∘ w,M.contDiff.contDiffAt.comp 0 reg,?_⟩
  exact eq.mono fun z hz r => congrArg L (hz r)

end Topological

variable [FiniteDimensional ℝ W]

/-- At one point a time derivative within the parameter set suffices.
For the spatial increment we use a uniform mean value bound nearby. -/
theorem hasFDerivWithinAt_uncurry [CompactSpace s] (h : SmoothPathGerms f s D)
    (op : IsOpen D) (ht : t ∈ s) (hx : x ∈ D) {v : B}
    (dt : HasDerivWithinAt (fun r => f r x) v s t) :
    HasFDerivWithinAt (uncurry f)
      ((ContinuousLinearMap.toSpanSingleton ℝ v).coprod (_root_.fderiv ℝ (f t) x))
      (s ×ˢ D) (t,x) := by
  let L := _root_.fderiv ℝ (f t) x
  let M := ContinuousLinearMap.toSpanSingleton ℝ v
  have ds : (fun q : ℝ × W => f q.1 q.2 - f q.1 x - L (q.2-x))
      =o[𝓝[s ×ˢ D] (t,x)] (fun q => q.2-x) := by
    rw [isLittleO_iff]
    intro ε he
    have ct := h.fderiv.continuousOn (t,x) ⟨ht,hx⟩
    obtain ⟨u,hu,w,hw,sub⟩ := mem_nhdsWithin_prod_iff.mp
      (ct.preimage_mem_nhdsWithin (ball_mem_nhds L he))
    rw [nhdsWithin_eq_nhds.mpr (op.mem_nhds hx)] at hw
    obtain ⟨δ,hδ,small⟩ := Metric.mem_nhds_iff.mp (inter_mem hw (op.mem_nhds hx))
    rw [nhdsWithin_prod_eq]
    filter_upwards [prod_mem_prod (inter_mem hu self_mem_nhdsWithin)
      (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hδ))] with q hq
    apply (convex_ball x δ).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (f' := _root_.fderiv ℝ (f q.1)) _ _ (mem_ball_self hδ) hq.2
    · exact fun z hz => ((h.contDiffAt hq.1.2 (small hz).2).differentiableAt
        (by simp)).hasFDerivAt.hasFDerivWithinAt
    · intro z hz
      rw [← dist_eq_norm]
      exact (mem_ball.mp (sub (show (q.1,z) ∈ u ×ˢ w from ⟨hq.1.1,(small hz).1⟩))).le
  have fst : Tendsto Prod.fst (𝓝[s ×ˢ D] (t,x)) (𝓝[s] t) := by
    rw [nhdsWithin_prod_eq]
    exact tendsto_fst
  have time := (hasFDerivWithinAt_iff_isLittleO.mp dt.hasFDerivWithinAt).comp_tendsto fst
  rw [hasFDerivWithinAt_iff_isLittleO]
  calc
    _ = (fun q : ℝ × W => (f q.1 x - f t x - M (q.1-t)) +
        (f q.1 q.2 - f q.1 x - L (q.2-x))) := by
      funext q
      change f q.1 q.2 - f t x - (M (q.1 - t) + L (q.2 - x)) = _
      abel
    _ =o[𝓝[s ×ˢ D] (t,x)] (fun q => q - (t,x)) :=
      (time.trans_isBigO (isBigO_of_le _ fun q => le_max_left _ _)).add
        (ds.trans_isBigO (isBigO_of_le _ fun q => le_max_right _ _))

end SmoothPathGerms

variable [FiniteDimensional ℝ W] [CompleteSpace B]

/-- Interchange a spatial derivative with a time derivative, including
both endpoints of the interval. The derivative is an operator-valued
curve with the operator norm topology. -/
theorem SmoothPathGerms.hasDerivWithinAt_fderiv (h : SmoothPathGerms f (Icc a b) D)
    (k : SmoothPathGerms g (Icc a b) D) (op : IsOpen D)
    (dt : ∀ y ∈ D, ∀ r ∈ Icc a b, HasDerivWithinAt (fun u => f u y) (g r y) (Icc a b) r)
    (hx : x ∈ D) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun r => _root_.fderiv ℝ (f r) x) (_root_.fderiv ℝ (g t) x)
      (Icc a b) t := by
  have cg := k.continuousOn
  have cd := k.fderiv.continuousOn
  have eq (t : ℝ) (ht : t ∈ Icc a b) :
      _root_.fderiv ℝ (f t) x =
        (∫ r in a..t, _root_.fderiv ℝ (g r) x) + _root_.fderiv ℝ (f a) x := by
    have sub : Icc a t ⊆ Icc a b := Icc_subset_Icc le_rfl ht.2
    have integral : (fun y => f t y - f a y) =ᶠ[𝓝 x] (fun y => ∫ r in a..t, g r y) := by
      filter_upwards [op.eventually_mem hx] with y hy
      refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun r => f r y) ht.1
        ((h.continuousOn.uncurry_right y hy).mono sub) ?_
        (((cg.uncurry_right y hy).mono sub).intervalIntegrable_of_Icc ht.1)).symm
      intro r hr
      exact (dt y hy r (sub (Ioo_subset_Icc_self hr))).hasDerivAt
        (Icc_mem_nhds hr.1 (hr.2.trans_le ht.2))
    have dom : MapsTo Prod.swap (D ×ˢ Icc a b) (Icc a b ×ˢ D) :=
      fun _ hz => ⟨hz.2,hz.1⟩
    have der := hasFDerivAt_integral_of_continuousOn_fderiv
      (F := fun y r => g r y) (𝕜 := ℝ) (μ := volume)
      (op.mem_nhds hx) isCompact_Icc measurableSet_Ioc measure_Ioc_lt_top.ne
      (Ioc_subset_Icc_self.trans sub) (cg.comp continuous_swap.continuousOn dom)
      (fun r hr y hy => ((k.contDiffAt hr hy).differentiableAt (by simp)).differentiableWithinAt)
      (cd.comp continuous_swap.continuousOn dom)
    simp only [intervalIntegral.integral_of_le ht.1] at integral ⊢
    have diff (r) (hr : r ∈ Icc a b) :=
      ((h.contDiffAt hr hx).differentiableAt (by simp)).hasFDerivAt
    have d := (diff t ht).sub (diff a (left_mem_Icc.mpr (ht.1.trans ht.2)))
    exact sub_eq_iff_eq_add.mp (d.unique (der.congr_of_eventuallyEq integral))
  have := Fact.mk ht
  have ct := cd.uncurry_right x hx
  have d := intervalIntegral.integral_hasDerivWithinAt_right (s := Icc a b)
    ((ct.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1)
    (ct.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (ct t ht)
  exact (d.add_const (_root_.fderiv ℝ (f a) x)).congr_of_mem eq ht

/-- Any sequence of successive time derivatives with spatially smooth
path-valued representatives gives joint smoothness on the closed slab. -/
theorem contDiffOn_uncurry_of_time_derivatives (hab : a < b) (op : IsOpen D)
    {u : ℕ → ℝ → W → B} (reg : ∀ m, SmoothPathGerms (u m) (Icc a b) D)
    (dt : ∀ m, ∀ y ∈ D, ∀ r ∈ Icc a b,
      HasDerivWithinAt (fun t => u m t y) (u (m+1) r y) (Icc a b) r) :
    ContDiffOn ℝ ∞ (uncurry (u 0)) (Icc a b ×ˢ D) := by
  refine contDiffOn_infty.mpr fun n => ?_
  induction n generalizing u with
  | zero => exact contDiffOn_zero.mpr (reg 0).continuousOn
  | succ n ih =>
    let L (q : ℝ × W) := (ContinuousLinearMap.toSpanSingleton ℝ (u 1 q.1 q.2)).coprod
      (fderiv ℝ (u 0 q.1) q.2)
    have unique := (uniqueDiffOn_Icc hab).prod op.uniqueDiffOn
    rw [Nat.cast_succ, contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn unique]
    refine ⟨by simp,L,contDiffOn_clm_apply.mpr ?_,fun q hq =>
      (reg 0).hasFDerivWithinAt_uncurry op hq.1 hq.2 (dt 0 q.2 hq.2 q.1 hq.1)⟩
    intro v
    have time := ih (u := fun m => u (m+1)) (fun m => reg (m+1)) (fun m => dt (m+1))
    let w (m : ℕ) (r : ℝ) (y : W) := fderiv ℝ (u m r) y v.2
    have spatial : ContDiffOn ℝ n (uncurry (w 0)) (Icc a b ×ˢ D) := by
      refine ih (u := w) (fun m =>
        (reg m).fderiv.map (ContinuousLinearMap.apply ℝ B v.2)) ?_
      intro m y hy r hr
      have d := (reg m).hasDerivWithinAt_fderiv (reg (m+1)) op (dt m) hy hr
      simpa only [map_zero,add_zero,w] using d.clm_apply (hasDerivWithinAt_const r (Icc a b) v.2)
    exact (contDiffOn_const (c := v.1) |>.smul time).add spatial

/-- Recover joint smoothness from the actual one-variable derivatives
within the closed time interval and their spatial path regularity. -/
theorem contDiffOn_uncurry_of_smoothPathGerms (hab : a < b) (op : IsOpen D)
    (h : ∀ y ∈ D, ContDiffOn ℝ ∞ (fun r => f r y) (Icc a b))
    (reg : ∀ m, SmoothPathGerms
      (fun t y => iteratedDerivWithin m (fun r => f r y) (Icc a b) t) (Icc a b) D) :
    ContDiffOn ℝ ∞ (uncurry f) (Icc a b ×ˢ D) := by
  let u (m : ℕ) (t : ℝ) (y : W) := iteratedDerivWithin m (fun r => f r y) (Icc a b) t
  have base : u 0 = f := by funext t y; simp only [u,iteratedDerivWithin_zero]
  rw [← base]
  refine contDiffOn_uncurry_of_time_derivatives hab op reg ?_
  intro m y hy r hr
  have d := ((h y hy).differentiableOn_iteratedDerivWithin
    (m := m) (by simp) (uniqueDiffOn_Icc hab) r hr).hasDerivWithinAt
  rw [← iteratedDerivWithin_succ] at d
  exact d

end Kahler
