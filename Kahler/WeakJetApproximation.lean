module

public import Kahler.LpApproximation
public import Kahler.WeakSecondLp
import Kahler.MollifyLp
import Kahler.MollifyWeakJet
import Kahler.ChartWeakSecond
import Kahler.InteriorBalls

/-! # Simultaneous interior approximation of a weak second jet

A single cutoff and a single sequence of normalized kernels work for
all three orders. No boundary regularity or differentiability of the
chosen representatives is required.
-/
@[expose] public section
noncomputable section
namespace Kahler
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure]
  {p : ENNReal} [Fact (1 ≤ p)] {U V R : Set E}

namespace Mollify

private theorem cutoff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {f : E → F} (hp : p ≠ ⊤) (mf : MemLp f p (ν.restrict U))
    (op : IsOpen R) (fin : ν R ≠ ⊤) (sub : R ⊆ U)
    (ck : IsCompact (closure V)) (inc : V ⊆ R)
    {b : ℕ → ContDiffBump (0:E)} (lim : Tendsto (fun n => (b n).rOut) atTop (𝓝 0)) :
    Integrable (R.indicator f) ν ∧ LpApprox (ν.restrict V) p
      (fun n => smooth ν (b n) (R.indicator f)) f := by
  let : IsFiniteMeasure (ν.restrict R) := isFiniteMeasure_restrict.mpr fin
  have m := mf.mono_measure (Measure.restrict_mono sub le_rfl)
  have i := (integrable_indicator_iff op.measurableSet).mpr (m.integrable Fact.out)
  have norm := (memLp_indicator_iff_restrict op.measurableSet.nullMeasurableSet).mpr m
  have small := tendsto_eLpNorm_sub hp norm i lim
  refine ⟨i,fun n => memLp_of_continuousOn_closure ν ck ?_,
    m.mono_measure (Measure.restrict_mono inc le_rfl),?_⟩
  · have sm : ContDiff ℝ ∞ (smooth ν (b n) (R.indicator f)) :=
      (b n).hasCompactSupport_normed.contDiff_convolution_left _ (b n).contDiff_normed
        i.locallyIntegrable
    exact sm.continuous.continuousOn
  · have eq : R.indicator f =ᵐ[ν.restrict V] f :=
      (indicator_ae_eq_restrict op.measurableSet.nullMeasurableSet).filter_mono
        (ae_mono (Measure.restrict_mono inc le_rfl))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds small
      (fun _ => bot_le) fun n => ?_
    rw [← eLpNorm_congr_ae (EventuallyEq.rfl.sub eq)]
    exact eLpNorm_mono_measure _ Measure.restrict_le_self

end Mollify

local instance weakJetNormedAddCommGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance weakJetNormedSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace

/-- Smooth approximation in the local W²ᵖ norm for every finite p ≥ 1. -/
theorem smooth_approximation_of_weak {f : E → ℝ} {G : E → E →L[ℝ] ℝ}
    {B : E → E →L[ℝ] E →L[ℝ] ℝ} (hp : p ≠ ⊤) (op : IsOpen U) (ov : IsOpen V)
    (ck : IsCompact (closure V)) (sub : closure V ⊆ U)
    (mf : MemLp f p (ν.restrict U)) (mg : MemLp G p (ν.restrict U))
    (mb : MemLp B p (ν.restrict U))
    (grad : HasWeakDifferentialOn ν U f G) (hess : HasWeakSecondOn ν U G B) :
    ∃ w : ℕ → E → ℝ, (∀ n, ContDiff ℝ ∞ (w n)) ∧ LpApprox (ν.restrict V) p w f ∧
      LpApprox (ν.restrict V) p (fun n => fderiv ℝ (w n)) G ∧
      LpApprox (ν.restrict V) p (fun n => fderiv ℝ (fderiv ℝ (w n))) B := by
  obtain ⟨R,oR,vr,ru,cr⟩ := exists_open_between_and_isCompact_closure ck op sub
  have fin := ((measure_mono subset_closure).trans_lt (cr.measure_lt_top (μ := ν))).ne
  have inc := subset_closure.trans vr
  have inside := subset_closure.trans ru
  obtain ⟨δ,hd,fit⟩ := ck.exists_cthickening_subset_open oR vr
  obtain ⟨r,_,hr,lim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  let b (n : ℕ) : ContDiffBump (0:E) :=
    ⟨_,_,half_pos (lt_min hd (hr n)),half_lt_self (lt_min hd (hr n))⟩
  have small : Tendsto (fun n => (b n).rOut) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
      (fun n => (b n).rOut_pos.le) (fun n => min_le_right _ _)
  have room (n : ℕ) (x : E) (hx : x ∈ V) : closedBall x (b n).rOut ⊆ R :=
    (closedBall_subset_closedBall (min_le_left δ (r n))).trans
      ((closedBall_subset_cthickening (subset_closure hx) δ).trans fit)
  obtain ⟨fi,fa⟩ := Mollify.cutoff hp mf oR fin inside ck inc small
  obtain ⟨gi,ga⟩ := Mollify.cutoff hp mg oR fin inside ck inc small
  obtain ⟨bi,ba⟩ := Mollify.cutoff (f := B) hp mb oR fin inside ck inc small
  have meas := oR.measurableSet.nullMeasurableSet (μ := ν)
  have g := (grad.mono inside).congr
    (indicator_ae_eq_restrict meas).symm (indicator_ae_eq_restrict meas).symm
  have k := (hess.mono inside).congr
    (indicator_ae_eq_restrict meas).symm (indicator_ae_eq_restrict meas).symm
  refine ⟨fun n => Mollify.smooth ν (b n) (R.indicator f),
    fun n => (b n).hasCompactSupport_normed.contDiff_convolution_left _
    (b n).contDiff_normed fi.locallyIntegrable,fa,ga.congr ?_ EventuallyEq.rfl,
    ba.congr ?_ EventuallyEq.rfl⟩
  · exact fun n => (ae_restrict_mem ov.measurableSet).mono fun x hx =>
      (Mollify.fderiv_smooth_of_weak oR fi gi g (b n) (room n x hx)).symm
  · exact fun n => (ae_restrict_mem ov.measurableSet).mono fun x hx =>
      (Mollify.fderiv_fderiv_smooth_of_weak oR fi gi bi g k (b n) (room n x hx)).symm

end Kahler
