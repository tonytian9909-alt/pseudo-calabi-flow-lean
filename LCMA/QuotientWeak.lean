module
public import LCMA.SmallQuotientBall
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith

/-! # Distributional first derivatives across one exceptional point

A short segment in any fixed direction avoids zero for almost all base
points, since the period cover identifies the bad segment with a subset
of a proper linear subspace. Integrate the one-dimensional fundamental
theorem along these segments and use translation invariance at both
endpoints. No pointwise bound on a derivative at zero is needed.
-/
@[expose] public section
noncomputable section
namespace LCMA.SmallQuotientBall
open MeasureTheory Metric Set Filter Topology
open scoped ContDiff

section Translations
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Γ : AddSubgroup E}
local notation "q" => QuotientAddGroup.mk' Γ

def directional (u : E ⧸ Γ → ℝ) (v : E) (x : E ⧸ Γ) : ℝ :=
  deriv (fun t : ℝ => u (x + q (t • v))) 0

theorem directional_lift {ξ : E ⧸ Γ → ℝ} (sm : ContDiff ℝ 1 (ξ ∘ q)) (v y : E) :
    HasDerivAt (fun t : ℝ => ξ (q y + q (t • v))) (fderiv ℝ (ξ ∘ q) y v) 0 := by
  have h := ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add y
  simpa [Function.comp_def,map_add] using
    ((sm.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt 0 h)

theorem directional_continuous {ξ : E ⧸ Γ → ℝ} (sm : ContDiff ℝ 1 (ξ ∘ q)) (v : E) :
    Continuous (directional ξ v) := by
  apply (QuotientAddGroup.isQuotientMap_mk Γ).continuous_iff.mpr
  have eq : directional ξ v ∘ QuotientAddGroup.mk = fun y => fderiv ℝ (ξ ∘ q) y v :=
    funext fun y => (directional_lift sm v y).deriv
  rw [eq]
  exact (sm.continuous_fderiv one_ne_zero).clm_apply continuous_const

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [IsClosed (Γ : Set E)] [MeasurableSpace (E ⧸ Γ)] [BorelSpace (E ⧸ Γ)]
  [CompactSpace (E ⧸ Γ)] (ν : Measure E) [ν.IsAddHaarMeasure]
  {μ : Measure (E ⧸ Γ)} [μ.IsAddHaarMeasure] {R : ℝ}

include ν in
theorem avoid_zero (hc : Chart Γ R) (hr : 0 < R) (hd : 2 ≤ Module.finrank ℝ E) (v : E) :
    ∃ a : ℝ, 0 < a ∧ ∀ᵐ x ∂μ, ∀ t ∈ Icc 0 a, x + q (t • v) ≠ 0 := by
  let a := R / (‖v‖ + 1)
  have ha : 0 < a := by unfold a; positivity
  have sm : ∀ t ∈ Icc 0 a, ‖t • v‖ < R := by
    intro t h
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h.1]
    have eq : a * (‖v‖+1) = R := div_mul_cancel₀ _ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right h.2 (norm_nonneg v)]
  let S := (fun t : ℝ => -q (t • v)) '' Icc 0 a
  have hq : Continuous q := QuotientAddGroup.continuous_mk
  have me : MeasurableSet S := (isCompact_Icc.image (by fun_prop : Continuous (fun t : ℝ =>
    -q (t • v)))).measurableSet
  have sb : S ⊆ ball 0 R := by
    rintro x ⟨t,ht,rfl⟩
    rw [mem_ball,dist_zero_right,norm_neg]
    exact QuotientAddGroup.norm_mk_le_norm.trans_lt (sm t ht)
  let L := Submodule.span ℝ ({v} : Set E)
  have proper : L ≠ ⊤ := by
    intro bad
    have h : Module.finrank ℝ L ≤ 1 := by
      simpa [L] using finrank_span_le_ncard (R := ℝ) {v} (finite_singleton _)
    rw [bad] at h
    simp at h
    omega
  have sub : q ⁻¹' S ∩ ball 0 R ⊆ (L : Set E) := by
    rintro y ⟨⟨t,ht,eq⟩,hy⟩
    rw [mem_ball,dist_zero_right] at hy
    have e : q (y+t • v) = 0 := by rw [map_add,←eq,neg_add_cancel]
    have norm := hc (y+t • v) (by linarith [norm_add_le y (t • v),sm t ht])
    have zero : y+t • v = 0 := norm_eq_zero.mp (norm.symm.trans (by change ‖q (y+t • v)‖ = 0; rw [e,norm_zero]))
    rw [eq_neg_of_add_eq_zero_left zero]
    exact L.neg_mem (L.smul_mem _ (Submodule.subset_span (mem_singleton _)))
  have eq := congrArg (fun τ : Measure (E ⧸ Γ) => τ S) (restrict_eq Γ ν μ hc hr)
  rw [Measure.restrict_apply me,inter_eq_self_of_subset_left sb,smul_apply,smul_eq_mul,
    Measure.map_apply hq.measurable me,Measure.restrict_apply (me.preimage hq.measurable),
    measure_mono_null sub (ν.addHaar_submodule L proper),mul_zero] at eq
  refine ⟨a,ha,?_⟩
  have ae : ∀ᵐ x ∂μ, x ∉ S := by simpa only [ae_iff,not_not,ofPred_mem_eq] using eq
  filter_upwards [ae] with x hx
  exact fun t ht h => hx ⟨t,ht,(eq_neg_of_add_eq_zero_left h).symm⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem derivative_integral_zero {u g : E ⧸ Γ → ℝ} (v : E)
    (hu : Integrable u μ) (hg : Integrable g μ) (me : Measurable g)
    (diff : ∀ x ≠ 0, HasDerivAt (fun t : ℝ => u (x + q (t • v))) (g x) 0)
    {a : ℝ} (ha : 0 < a) (avoid : ∀ᵐ x ∂μ, ∀ t ∈ Icc 0 a, x + q (t • v) ≠ 0) :
    (∫ x, g x ∂μ) = 0 := by
  let H := fun (x : E ⧸ Γ) (t : ℝ) => g (x + q (t • v))
  have hq : Continuous q := QuotientAddGroup.continuous_mk
  have h : Integrable (Function.uncurry H) (μ.prod (volume.restrict (Ioc 0 a))) := by
    have m : Measurable (Function.uncurry H) :=
      me.comp (by fun_prop : Measurable (fun p : (E ⧸ Γ) × ℝ => p.1 + q (p.2 • v)))
    refine (integrable_prod_iff' m.aestronglyMeasurable).mpr ⟨?_,?_⟩
    · exact ae_of_all _ fun t => ((measurePreserving_add_right μ (q (t • v))).integrable_comp hg.1).mpr hg
    · simp only [Function.uncurry,H,integral_add_right_eq_self (fun x => ‖g x‖)]
      exact integrable_const _
  have ft : ∀ᵐ x ∂μ, (∫ t in Ioc 0 a, H x t) = u (x + q (a • v)) - u x := by
    filter_upwards [avoid,h.prod_right_ae] with x hx hi
    have d : ∀ t ∈ uIcc 0 a, HasDerivAt (fun s : ℝ => u (x + q (s • v))) (H x t) t := by
      rw [uIcc_of_le ha.le]
      intro t ht
      have p := (diff _ (hx t ht)).comp_of_eq t ((hasDerivAt_id' t).sub_const t) (sub_self t).symm
      simpa [H,Function.comp_def,sub_smul,map_sub,add_assoc] using p
    have int : IntervalIntegrable (H x) volume 0 a :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).mpr hi
    rw [← intervalIntegral.integral_of_le ha.le,intervalIntegral.integral_eq_sub_of_hasDerivAt d int]
    simp
  have eq := integral_integral_swap (f := H) h
  have hu' : Integrable (fun x => u (x + q (a • v))) μ :=
    ((measurePreserving_add_right μ (q (a • v))).integrable_comp hu.1).mpr hu
  rw [integral_congr_ae ft, integral_sub hu' hu,integral_add_right_eq_self,sub_self] at eq
  simp only [H,integral_add_right_eq_self,setIntegral_const,Real.volume_real_Ioc,sub_zero,
    max_eq_left ha.le,smul_eq_mul] at eq
  exact (mul_eq_zero.mp eq.symm).resolve_left ha.ne'

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem measurable_directional {u : E ⧸ Γ → ℝ} {v : E} (me : Measurable u)
    (diff : ∀ x ≠ 0, HasDerivAt (fun t : ℝ => u (x + q (t • v))) (directional u v x) 0) :
    Measurable (directional u v) := by
  apply measurable_of_measurable_on_compl_singleton 0
  let D := fun t : ℝ => fun x : {x : E ⧸ Γ | x ≠ 0} =>
    t⁻¹ • (u (x.val + q (t • v)) - u x.val)
  refine measurable_of_tendsto_metrizable' (f := D) (𝓝[≠] 0) (fun t => ?_) ?_
  · unfold D
    fun_prop
  rw [tendsto_pi_nhds]
  intro x
  simpa [D] using (diff x.val x.property).tendsto_slope_zero

include ν in
/-- Distributional derivative in an arbitrary flat direction. -/
theorem weak_directional (hc : Chart Γ R) (hr : 0 < R) (hd : 2 ≤ Module.finrank ℝ E)
    {u : E ⧸ Γ → ℝ} {v : E} (me : Measurable u) (hi : Integrable u μ)
    (diff : ∀ x ≠ 0, HasDerivAt (fun t : ℝ => u (x + q (t • v))) (directional u v x) 0)
    (hg : Integrable (directional u v) μ) {ξ : E ⧸ Γ → ℝ} (ct : Continuous ξ)
    (sm : ContDiff ℝ 1 (ξ ∘ q)) :
    (∫ x, u x * directional ξ v x ∂μ) = -∫ x, directional u v x * ξ x ∂μ := by
  have cd := directional_continuous sm v
  have md := measurable_directional me diff
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn ct.continuousOn
  obtain ⟨D,hD⟩ := isCompact_univ.exists_bound_of_continuousOn cd.continuousOn
  have hc' := ae_of_all μ (fun x => hC x (mem_univ x))
  have hd' := ae_of_all μ (fun x => hD x (mem_univ x))
  have first := hg.mul_bdd ct.aestronglyMeasurable hc'
  have second := hi.mul_bdd cd.aestronglyMeasurable hd'
  obtain ⟨a,ha,avoid⟩ := avoid_zero ν (μ := μ) hc hr hd v
  have dξ (x : E ⧸ Γ) : HasDerivAt (fun t : ℝ => ξ (x + q (t • v))) (directional ξ v x) 0 := by
    obtain ⟨y,rfl⟩ := QuotientAddGroup.mk_surjective x
    exact (directional_lift sm v y).differentiableAt.hasDerivAt
  have h := derivative_integral_zero v (hi.mul_bdd ct.aestronglyMeasurable hc')
    (first.add second) (by fun_prop) (fun x hx => (diff x hx).mul (dξ x) |>.congr_deriv
      (by simp)) ha avoid
  simp only [Pi.add_apply,integral_add first second] at h
  exact eq_neg_of_add_eq_zero_right h

end Translations

open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Γ : AddSubgroup E} {p g : ℝ → ℝ} {R : ℝ}
local notation "q" => QuotientAddGroup.mk' Γ

private theorem clip_deriv (dp : ∀ s ∈ Ioc 0 R, HasDerivAt p (g s) s) (zero : g R = 0)
    {s : ℝ} (h : s ∈ Ioc 0 R) : HasDerivAt (fun t => p (min t R)) (g s) s := by
  rcases h.2.eq_or_lt with l | l
  · subst s
    rw [← hasDerivWithinAt_univ,← Iic_union_Ici (a := R)]
    apply HasDerivWithinAt.union
    · exact (dp R h).hasDerivWithinAt.congr_of_mem (fun t ht => by rw [min_eq_left ht]) le_rfl
    rw [zero]
    exact (hasDerivWithinAt_const R _ (p R)).congr_of_mem
      (fun t ht => by rw [min_eq_right ht]) le_rfl
  refine (dp s h).congr_of_eventuallyEq ?_
  filter_upwards [eventually_lt_nhds l] with t ht
  rw [min_eq_left ht.le]

private theorem norm_line {y : E} (hy : 0 < ‖y‖) (v : E) :
    HasDerivAt (fun t : ℝ => ‖y + t • v‖) (⟪y, v⟫ / ‖y‖) 0 := by
  have d := (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add y).norm_sq
  have e := d.sqrt (by simp [hy.ne'])
  simpa [Real.sqrt_sq (norm_nonneg _),mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)] using e

/-- In the quotient chart the full directional derivative is obtained
from the Euclidean unit vector, not only from the radial test direction. -/
theorem chart_deriv (hc : Chart Γ R) (dp : ∀ s ∈ Ioc 0 R, HasDerivAt p (g s) s)
    (zero : g R = 0) {y : E} (h : ‖y‖ ∈ Ioc 0 R) (v : E) (c : ℝ) :
    HasDerivAt (fun t : ℝ => p (min ‖q y + q (t • v)‖ R) - c)
      (g ‖y‖ * (⟪y,v⟫ / ‖y‖)) 0 := by
  have d := ((clip_deriv dp zero h).comp_of_eq 0 (norm_line h.1 v) (by simp)).sub_const c
  refine d.congr_of_eventuallyEq ?_
  have near : ∀ᶠ t : ℝ in 𝓝 0, ‖y + t • v‖ < 3*R := by
    refine (by fun_prop : Continuous (fun t : ℝ => ‖y + t • v‖)).continuousAt.eventually
      (eventually_lt_nhds ?_)
    simp only [zero_smul, add_zero]
    linarith [h.1,h.2]
  filter_upwards [near] with t ht
  rw [← map_add]
  change p (min ‖((y + t • v : E) : E ⧸ Γ)‖ R) - c = _
  rw [hc _ ht]
  rfl

variable [IsClosed (Γ : Set E)]

/-- The directional derivative exists off the center and is bounded by
the radial derivative times the length of the testing direction. -/
theorem clipped_bound (hc : Chart Γ R) (hr : 0 < R)
    (dp : ∀ s ∈ Ioc 0 R, HasDerivAt p (g s) s) (zero : g R = 0)
    (v : E) (c : ℝ) {x : E ⧸ Γ} (ne : x ≠ 0) :
    let u := fun z : E ⧸ Γ => p (min ‖z‖ R) - c
    HasDerivAt (fun t : ℝ => u (x + q (t • v))) (directional u v x) 0 ∧
      ‖directional u v x‖ ≤ ‖(ball 0 R).indicator (fun z : E ⧸ Γ => g ‖z‖) x * ‖v‖‖ := by
  intro u
  rcases le_or_gt ‖x‖ R with h | h
  · obtain ⟨y,eq,lt⟩ := lift Γ (show x ∈ ball 0 (2*R) by
      rw [mem_ball,dist_zero_right];linarith)
    have ex : ‖x‖ = ‖y‖ := eq ▸ hc y (by linarith)
    have hy : ‖y‖ ∈ Ioc 0 R := ex ▸ (show ‖x‖ ∈ Ioc 0 R from ⟨norm_pos_iff.mpr ne,h⟩)
    have d : HasDerivAt (fun t : ℝ => u (x + q (t • v))) (g ‖y‖ * (⟪y,v⟫ / ‖y‖)) 0 := by
      rw [← eq]
      exact chart_deriv hc dp zero hy v c
    rw [show directional u v x = _ from d.deriv]
    refine ⟨d,?_⟩
    have hp := hy.1
    have b : |⟪y,v⟫ / ‖y‖| ≤ ‖v‖ := by
      rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,mul_comm]
      exact abs_real_inner_le_norm _ _
    rcases h.eq_or_lt with h | h
    · have e := ex.symm.trans h
      simp [indicator,mem_ball,dist_zero_right,h,e,zero]
    have m : x ∈ ball 0 R := by rwa [mem_ball,dist_zero_right]
    rw [indicator_of_mem m,ex,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_mul,
      abs_of_nonneg (norm_nonneg v)]
    exact mul_le_mul_of_nonneg_left b (abs_nonneg _)
  · have hq : Continuous q := QuotientAddGroup.continuous_mk
    have near : ∀ᶠ t : ℝ in 𝓝 0, R < ‖x + q (t • v)‖ := by
      refine (by fun_prop : Continuous (fun t : ℝ => ‖x + q (t • v)‖)).continuousAt.eventually
        (eventually_gt_nhds ?_)
      simpa
    have d : HasDerivAt (fun t : ℝ => u (x + q (t • v))) 0 0 := by
      refine (hasDerivAt_const 0 (p R - c)).congr_of_eventuallyEq ?_
      filter_upwards [near] with t ht
      exact congrArg (fun z => p z - c) (min_eq_right ht.le)
    rw [show directional u v x = _ from d.deriv]
    exact ⟨d,by rw [norm_zero]; exact norm_nonneg _⟩

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace (E ⧸ Γ)] [BorelSpace (E ⧸ Γ)] [CompactSpace (E ⧸ Γ)]
  (ν : Measure E) [ν.IsAddHaarMeasure]
  {μ : Measure (E ⧸ Γ)} [μ.IsAddHaarMeasure] [NullSingletonClass μ]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [CompactSpace (E ⧸ Γ)] in
theorem measurable_clipped (hr : 0 < R) (dp : ∀ s ∈ Ioc 0 R, HasDerivAt p (g s) s) (c : ℝ) :
    Measurable (fun z : E ⧸ Γ => p (min ‖z‖ R) - c) := by
  apply measurable_of_measurable_on_compl_singleton 0
  apply Continuous.measurable
  have cp : ContinuousOn p (Ioc 0 R) := fun _ h => (dp _ h).continuousAt.continuousWithinAt
  exact (cp.comp_continuous
    ((continuous_norm.comp continuous_subtypeVal).min continuous_const)
    (fun x => ⟨lt_min (norm_pos_iff.mpr x.property) hr,min_le_right _ _⟩)).sub continuous_const

include ν in
/-- The clipped radial function has all its distributional first
derivatives in L², including across the outer sphere and the center. -/
theorem clipped_weak (hc : Chart Γ R) (hr : 0 < R) (hd : 2 ≤ Module.finrank ℝ E)
    (dp : ∀ s ∈ Ioc 0 R, HasDerivAt p (g s) s) (zero : g R = 0)
    (hg : MemLp ((ball 0 R).indicator (fun z : E ⧸ Γ => g ‖z‖)) 2 μ) (c : ℝ)
    (hu : MemLp (fun z : E ⧸ Γ => p (min ‖z‖ R) - c) 2 μ) (v : E) :
    let u := fun z : E ⧸ Γ => p (min ‖z‖ R) - c
    MemLp (directional u v) 2 μ ∧
      ∀ ξ : E ⧸ Γ → ℝ, Continuous ξ → ContDiff ℝ 1 (ξ ∘ q) →
        (∫ x, u x * directional ξ v x ∂μ) = -∫ x, directional u v x * ξ x ∂μ := by
  intro u
  have me : Measurable u := measurable_clipped hr dp c
  have diff : ∀ x ≠ 0, HasDerivAt (fun t : ℝ => u (x + q (t • v))) (directional u v x) 0 :=
    fun _ hx => (clipped_bound hc hr dp zero v c hx).1
  have du : MemLp (directional u v) 2 μ := by
    refine (hg.mul_const ‖v‖).of_le (measurable_directional me diff).aestronglyMeasurable ?_
    filter_upwards [μ.ae_ne 0] with x hx
    exact (clipped_bound hc hr dp zero v c hx).2
  exact ⟨du,fun _ ct sm => weak_directional ν hc hr hd me (hu.integrable (by norm_num)) diff
    (du.integrable (by norm_num)) ct sm⟩

end LCMA.SmallQuotientBall
