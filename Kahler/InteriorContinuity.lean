module

public import Kahler.InteriorLpReference
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Tactic.NormNum

/-! # Continuity of interior derivative moments

Apply one uniform interior estimate to the difference of two solutions.
Only the spatial Hessian at the fixed parameter occurs on the right.
-/

@[expose] public section
noncomputable section
namespace Kahler.Schauder
open Filter MeasureTheory Set
open scoped Topology

/-- Joint continuity over a relatively compact spatial set gives convergence
of all positive finite moments of the increment. -/
theorem moment_sub_tendsto {E T : Type*} [MetricSpace E] [MeasurableSpace E]
    [TopologicalSpace T] (ν : Measure E) [IsFiniteMeasureOnCompacts ν]
    {p : ℝ} {V : Set E} {I : Set T} {g : T → E → ℝ}
    (hp : 0 < p) (compact : IsCompact (closure V))
    (cg : ContinuousOn (Function.uncurry g) (I ×ˢ closure V))
    {s : T} (hs : s ∈ I) :
    Tendsto (fun t => ∫ y in V, |g t y - g s y| ^ p ∂ν) (𝓝[I] s) (𝓝 0) := by
  let _ : CompactSpace (closure V) := isCompact_iff_compactSpace.mp compact
  let F : C(I × ↥(closure V), ℝ) := ⟨fun z => g z.1 z.2,
    cg.comp_continuous ((continuous_subtypeVal.comp continuous_fst).prodMk
      (continuous_subtypeVal.comp continuous_snd)) fun z => ⟨z.1.property, z.2.property⟩⟩
  let r : I := ⟨s, hs⟩
  have h : Tendsto (fun t : I => dist (F.curry t) (F.curry r)) (𝓝 r) (𝓝 0) := by
    simpa only [dist_self] using (F.curry.continuous.tendsto r).dist
      (tendsto_const_nhds (x := F.curry r))
  have upper := (h.rpow_const_nhds_zero hp).mul_const (ν.real V)
  rw [zero_mul] at upper
  rw [nhdsWithin_eq_map_subtypeVal hs, tendsto_map'_iff]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds upper
    (fun t => integral_nonneg fun y => Real.rpow_nonneg (abs_nonneg _) _) ?_
  intro t
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine norm_setIntegral_le_of_norm_le_const
    ((measure_mono subset_closure).trans_lt compact.measure_lt_top) fun y hy => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  apply Real.rpow_le_rpow (abs_nonneg _) _ hp.le
  rw [← Real.dist_eq]
  exact ContinuousMap.dist_apply_le_dist (f := F.curry t) (g := F.curry r) ⟨y, subset_closure hy⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem derivativePair_sub {v w : E → ℝ} {y : E} (hv : ContDiffAt ℝ 2 v y)
    (hw : ContDiffAt ℝ 2 w y) :
    derivativePair (v - w) y = derivativePair v y - derivativePair w y := by
  have e : fderiv ℝ (v - w) =ᶠ[𝓝 y] fderiv ℝ v - fderiv ℝ w := by
    filter_upwards [hv.eventually (by simp), hw.eventually (by simp)] with z a b
    exact fderiv_sub (a.differentiableAt (by norm_num)) (b.differentiableAt (by norm_num))
  exact Prod.ext e.self_of_nhds (e.fderiv_eq.trans (fderiv_sub
    ((hv.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
    ((hw.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)))

variable [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [IsFiniteMeasureOnCompacts ν]

/-- A common interior estimate gives continuity of both spatial derivatives
without joint continuity assumptions on either derivative. -/
theorem interior_moment_tendsto {p C : ℝ} {U V : Set E} {I : Set ℝ}
    {A : ℝ → E → Hess E →L[ℝ] ℝ} {u f : ℝ → E → ℝ}
    (hp : 1 < p) (op : IsOpen V) (compact : IsCompact (closure V))
    (ca : ContinuousOn (Function.uncurry A) (I ×ˢ closure V))
    (cu : ContinuousOn (Function.uncurry u) (I ×ˢ closure V))
    (cf : ContinuousOn (Function.uncurry f) (I ×ˢ closure V))
    (reg : ∀ t ∈ I, ∀ y ∈ closure V, ContDiffAt ℝ 2 (u t) y)
    (eq : ∀ t ∈ I, ∀ y ∈ V, A t y (fderiv ℝ (fderiv ℝ (u t)) y) = f t y)
    (est : ∀ t ∈ I, InteriorMomentAt ν p U V (A t) C)
    {s : ℝ} (hs : s ∈ I) :
    Tendsto (fun t => ∫ y in U, ‖derivativePair (u t - u s) y‖ ^ p ∂ν)
      (𝓝[I] s) (𝓝 0) := by
  let g (t : ℝ) (y : E) := f t y - A t y (fderiv ℝ (fderiv ℝ (u s)) y)
  have ch : ContinuousOn (fderiv ℝ (fderiv ℝ (u s))) (closure V) := fun y hy =>
    (((reg s hs y hy).fderiv_right (m := 1) (by norm_num)).fderiv_right
      (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  have cg : ContinuousOn (Function.uncurry g) (I ×ˢ closure V) :=
    cf.sub (ca.clm_apply (ch.comp continuousOn_snd (fun _ h => h.2)))
  have pos := zero_lt_one.trans hp
  have upper := ((moment_sub_tendsto ν pos compact cu hs).add
    (moment_sub_tendsto ν pos compact cg hs)).const_mul C
  rw [zero_add, mul_zero] at upper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
    (.of_forall fun _ => integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  refine (est t ht (u t - u s) fun y hy => (reg t ht y hy).sub (reg s hs y hy)).trans_eq ?_
  refine congrArg (fun a => C * ((∫ y in V, |u t y - u s y| ^ p ∂ν) + a))
    (setIntegral_congr_fun op.measurableSet fun y hy => ?_)
  have e := congrArg Prod.snd (derivativePair_sub (reg t ht y (subset_closure hy))
    (reg s hs y (subset_closure hy)))
  simp only [derivativePair, Prod.snd_sub] at e
  simp only [e, map_sub, eq t ht y hy, g, eq s hs y hy, sub_self, sub_zero]

end Kahler.Schauder
