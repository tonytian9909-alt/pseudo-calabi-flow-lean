module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.ContinuousMap.Compact

/-! # Residuals for equations with varying coefficients

Keep the solution at the base parameter fixed. Uniform changes in the
right-hand side and the operator give an explicit bound on the residual
in terms of just this one Lᵖ function.
-/
@[expose] public section
namespace Kahler.Schauder
open Filter MeasureTheory Set
open scoped Topology ENNReal

variable {E F : Type*} [MeasurableSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {p : ℝ≥0∞}

/-- The operator and source can vary by at most D, measured together
in the product norm. Only the unperturbed solution enters the cost. -/
theorem residual_moment_le {μ : Measure E} [IsFiniteMeasure μ]
    {A A₀ : E → F →L[ℝ] ℝ} {f f₀ : E → ℝ} {u : E → F} {D : ℝ}
    (ha : AEStronglyMeasurable A μ) (hf : AEStronglyMeasurable f μ)
    (hu : MemLp u p μ) (eq : ∀ᵐ x ∂μ, A₀ x (u x) = f₀ x) (hd : 0 ≤ D)
    (cap : ∀ᵐ x ∂μ, dist (f x, A x) (f₀ x, A₀ x) ≤ D) :
    (∫ x, |f x - A x (u x)| ^ p.toReal ∂μ) ≤
      D ^ p.toReal * ∫ x, (1 + ‖u x‖) ^ p.toReal ∂μ := by
  let w (x : E) : ℝ := 1 + ‖u x‖
  have wm : MemLp w p μ := (memLp_const (1 : ℝ)).add hu.norm
  have wn (x : E) : ‖w x‖ = 1 + ‖u x‖ :=
    (Real.norm_eq_abs _).trans (abs_of_nonneg (add_nonneg zero_le_one (norm_nonneg _)))
  have bound : ∀ᵐ x ∂μ, ‖f x - A x (u x)‖ ≤ D * ‖w x‖ := by
    filter_upwards [eq, cap] with x hx h
    rw [Prod.dist_eq, max_le_iff, dist_eq_norm, dist_eq_norm] at h
    have e : f x - A x (u x) = (f x - f₀ x) - (A x - A₀ x) (u x) := by
      rw [_root_.sub_apply, hx, sub_sub_sub_cancel_right]
    rw [e, wn, mul_add, mul_one]
    exact (norm_sub_le _ _).trans (add_le_add h.1 ((A x - A₀ x).le_of_opNorm_le h.2 _))
  have ev : Continuous (fun z : (F →L[ℝ] ℝ) × F => z.1 z.2) :=
    continuous_fst.clm_apply continuous_snd
  have m : MemLp (fun x => f x - A x (u x)) p μ :=
    wm.of_le_mul (hf.sub (ev.comp_aestronglyMeasurable (ha.prodMk hu.aestronglyMeasurable))) bound
  have int := wm.integrable_norm_rpow'
  simp only [wn] at int
  rw [← integral_const_mul]
  refine integral_mono_ae (by simpa only [Real.norm_eq_abs] using m.integrable_norm_rpow')
    (int.const_mul _) (bound.mono fun x h => ?_)
  have le := Real.rpow_le_rpow (z := p.toReal) (norm_nonneg _) h ENNReal.toReal_nonneg
  rwa [Real.mul_rpow hd (norm_nonneg _), wn, Real.norm_eq_abs] at le

variable [Fact (1 ≤ p)]

/-- Continuity of the residual moment needs no joint regularity of B.
The exceptional null sets in the equation may depend on the parameter. -/
theorem residual_moment_tendsto [TopologicalSpace E] [OpensMeasurableSpace E]
    {ν : Measure E} [IsFiniteMeasureOnCompacts ν] {I : Set ℝ} {V : Set E}
    {A : ℝ → E → F →L[ℝ] ℝ} {f : ℝ → E → ℝ} {B : ℝ → E → F}
    (ht : p ≠ ∞) (compact : IsCompact (closure V)) (op : IsOpen V)
    (ca : ContinuousOn (Function.uncurry A) (I ×ˢ closure V))
    (cf : ContinuousOn (Function.uncurry f) (I ×ˢ closure V))
    (mem : ∀ t ∈ I, MemLp (B t) p (ν.restrict V))
    (eq : ∀ t ∈ I, ∀ᵐ x ∂ν.restrict V, A t x (B t x) = f t x)
    {s : ℝ} (hs : s ∈ I) :
    Tendsto (fun t => ∫ x in V, |A t x ((B t - B s) x)| ^ p.toReal ∂ν) (𝓝[I] s) (𝓝 0) := by
  let _ : CompactSpace (closure V) := isCompact_iff_compactSpace.mp compact
  let _ : IsFiniteMeasure (ν.restrict V) :=
    isFiniteMeasure_restrict.mpr ((measure_mono subset_closure).trans_lt compact.measure_lt_top).ne
  let G : C(I × ↥(closure V), ℝ × (F →L[ℝ] ℝ)) := ⟨fun z => (f z.1 z.2, A z.1 z.2),
    (cf.prodMk ca).comp_continuous ((continuous_subtypeVal.comp continuous_fst).prodMk
      (continuous_subtypeVal.comp continuous_snd)) fun z => ⟨z.1.property, z.2.property⟩⟩
  let r : I := ⟨s, hs⟩
  have h : Tendsto (fun t : I => dist (G.curry t) (G.curry r)) (𝓝 r) (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp (G.curry.continuous.tendsto r)
  have hp := ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' ht
  have upper := (h.rpow_const_nhds_zero hp).mul_const (∫ x in V, (1 + ‖B s x‖) ^ p.toReal ∂ν)
  rw [zero_mul] at upper
  rw [nhdsWithin_eq_map_subtypeVal hs, tendsto_map'_iff]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds upper
    (fun t => integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) ?_
  intro t
  have inc : MapsTo (fun x => (t.val,x)) (closure V) (I ×ˢ closure V) :=
    fun _ hx => ⟨t.property, hx⟩
  have a : ContinuousOn (A t) (closure V) :=
    ca.comp (continuousOn_const.prodMk continuousOn_id) inc
  have d : ContinuousOn (f t) (closure V) :=
    cf.comp (continuousOn_const.prodMk continuousOn_id) inc
  refine le_trans (le_of_eq (integral_congr_ae ?_)) (residual_moment_le
    (a.aestronglyMeasurable_of_subset_isCompact compact op.measurableSet subset_closure)
    (d.aestronglyMeasurable_of_subset_isCompact compact op.measurableSet subset_closure)
    (mem s hs) (eq s hs) dist_nonneg ?_)
  · filter_upwards [eq t t.property] with x hx
    simp only [Pi.sub_apply, map_sub, hx]
  · filter_upwards [ae_restrict_mem op.measurableSet] with x hx
    exact ContinuousMap.dist_apply_le_dist (f := G.curry t) (g := G.curry r) ⟨x, subset_closure hx⟩

end Kahler.Schauder
