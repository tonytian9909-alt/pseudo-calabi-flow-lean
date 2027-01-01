module

public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.Linarith

/-! # Haar measure in a small ball of an additive quotient

For a discrete period group, the quotient norm and the original norm
agree near zero. The two volume measures can have different normalizations.
A local convolution calculation identifies the factor, without choosing
a fundamental domain or its boundary.
-/
@[expose] public section
noncomputable section
namespace LCMA.SmallQuotientBall
open MeasureTheory Set Metric
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] (Γ : AddSubgroup E)
  {R : ℝ}

def Chart (Γ : AddSubgroup E) (R : ℝ) : Prop :=
  ∀ y : E, ‖y‖ < 3*R → ‖(y : E ⧸ Γ)‖ = ‖y‖

theorem exists_chart [DiscreteTopology Γ] {r : ℝ} (hr : 0 < r) :
    ∃ R, 0 < R ∧ R ≤ r ∧ Chart Γ R := by
  have dis : IsDiscrete (Γ : Set E) := SetLike.isDiscrete_iff_discreteTopology.mpr inferInstance
  obtain ⟨ε,hε,small⟩ := exists_ball_inter_eq_singleton_of_mem_discrete dis Γ.zero_mem
  refine ⟨min r (ε/6),lt_min hr (by positivity), min_le_left _ _, ?_⟩
  intro y hy
  refine le_antisymm QuotientAddGroup.norm_mk_le_norm ?_
  rw [QuotientAddGroup.norm_mk, le_infDist ⟨0,Γ.zero_mem⟩]
  intro z hz
  by_contra! h
  have hz' : z ∈ ball 0 ε := by
    rw [mem_ball,dist_zero_right]
    have hdist := dist_triangle z y 0
    rw [dist_zero_right,dist_zero_right,dist_comm z] at hdist
    linarith [min_le_right r (ε/6)]
  have zero : z ∈ ball 0 ε ∩ (Γ : Set E) := ⟨hz',hz⟩
  rw [small, mem_singleton_iff] at zero
  simp [zero] at h

theorem lift {x : E ⧸ Γ} (hx : x ∈ ball 0 R) :
    ∃ z : E, (z : E ⧸ Γ) = x ∧ ‖z‖ < R := by
  rw [mem_ball,dist_zero_right] at hx
  obtain ⟨z,hz,lt⟩ := QuotientAddGroup.exists_norm_mk_lt x (sub_pos.mpr hx)
  exact ⟨z,hz,by linarith⟩

variable [MeasurableSpace E] [BorelSpace E] [ProperSpace E]
  [MeasurableSpace (E ⧸ Γ)] [BorelSpace (E ⧸ Γ)] [CompactSpace (E ⧸ Γ)]
  (ν : Measure E) [ν.IsAddHaarMeasure] (μ : Measure (E ⧸ Γ)) [μ.IsAddHaarMeasure]

local notation "q" => (QuotientAddGroup.mk' Γ)
local notation "D" => ball (0 : E) R
local notation "B" => ball (0 : E ⧸ Γ) R
local notation "W" => ball (0 : E) (2*R)

omit [CompactSpace (E ⧸ Γ)] in
private theorem inner (hc : Chart Γ R) {A : Set (E ⧸ Γ)} (ha : MeasurableSet A)
    (sub : A ⊆ B) {x : E ⧸ Γ} (hx : x ∈ B) :
    (∫⁻ y in W, A.indicator (1 : E ⧸ Γ → ℝ≥0∞) (q y - x) ∂ν) =
      ν (q ⁻¹' A ∩ D) := by
  obtain ⟨z,rfl,hz⟩ := lift Γ hx
  have hq : Measurable q := QuotientAddGroup.continuous_mk.measurable
  change (∫⁻ y in W, ((fun y => q y - q z) ⁻¹' A).indicator (1 : E → ℝ≥0∞) y ∂ν) = _
  have me : Measurable (fun y => q y - q z) := hq.sub measurable_const
  rw [lintegral_indicator_one (ha.preimage me),Measure.restrict_apply (ha.preimage me)]
  have eq : (fun y => q y - q z) ⁻¹' A ∩ W = (fun y => y - z) ⁻¹' (q ⁻¹' A ∩ D) := by
    ext y
    simp only [mem_inter_iff,mem_preimage, map_sub,mem_ball,dist_zero_right]
    constructor
    · rintro ⟨hy,h⟩
      have l := sub hy
      rw [mem_ball, dist_zero_right, ← map_sub] at l
      change ‖((y-z : E) : E ⧸ Γ)‖ < R at l
      rw [hc _ (by linarith [norm_sub_le y z])] at l
      exact ⟨hy,l⟩
    · rintro ⟨hy,h⟩
      exact ⟨hy,by linarith [norm_le_norm_sub_add y z]⟩
  rw [eq, (measurePreserving_sub_right ν z).measure_preimage
    (((ha.preimage hq).inter measurableSet_ball).nullMeasurableSet)]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem exchange {A C : Set (E ⧸ Γ)} (ha : MeasurableSet A) (hb : MeasurableSet C)
    (y : E) :
    (∫⁻ x in C, A.indicator (1 : E ⧸ Γ → ℝ≥0∞) (q y - x) ∂μ) =
      (∫⁻ x in A, C.indicator (1 : E ⧸ Γ → ℝ≥0∞) (q y - x) ∂μ) := by
  let f := C.indicator (fun x => A.indicator (1 : E ⧸ Γ → ℝ≥0∞) (q y - x))
  have me : Measurable f :=
    ((measurable_one.indicator ha).comp (measurable_const.sub measurable_id)).indicator hb
  have eq := (μ.measurePreserving_sub_left (q y)).lintegral_comp me
  rw [← lintegral_indicator hb, ← lintegral_indicator ha]
  refine eq.symm.trans ?_
  apply lintegral_congr
  intro x
  have back : q y - (q y - x) = x := by abel
  by_cases ha' : x ∈ A <;> by_cases hb' : q y - x ∈ C <;>
    simp only [f,indicator,ha',hb',back,ite_true,ite_false,Pi.one_apply]

private theorem average (hc : Chart Γ R) {A C : Set (E ⧸ Γ)}
    (ha : MeasurableSet A) (hb : MeasurableSet C) (sa : A ⊆ B) (sb : C ⊆ B) :
    (∫⁻ y in W, ∫⁻ x in C, A.indicator (1 : E ⧸ Γ → ℝ≥0∞) (q y - x) ∂μ ∂ν) =
      ν (q ⁻¹' A ∩ D) * μ C := by
  have hq : Measurable q := QuotientAddGroup.continuous_mk.measurable
  have me : Measurable (Function.uncurry fun y : E => fun x : E ⧸ Γ =>
      A.indicator (1 : E ⧸ Γ → ℝ≥0∞) (q y - x)) :=
    (measurable_one.indicator ha).comp ((hq.comp measurable_fst).sub measurable_snd)
  rw [lintegral_lintegral_swap me.aemeasurable]
  refine Eq.trans (lintegral_congr_ae ?_) (setLIntegral_const _ _)
  filter_upwards [ae_restrict_mem hb] with x hx
  exact inner Γ ν hc ha sa (sb hx)

/-- Quotient volume with its actual normalization, on an injectivity ball. -/
theorem restrict_eq (hc : Chart Γ R) (hr : 0 < R) :
    μ.restrict B = (μ B / ν D) • (ν.restrict D).map q := by
  have hq : Measurable q := QuotientAddGroup.continuous_mk.measurable
  have hd : q ⁻¹' B ∩ D = D := by
    refine inter_eq_self_of_subset_right ?_
    intro y hy
    simp only [mem_preimage,mem_ball,dist_zero_right] at *
    exact QuotientAddGroup.norm_mk_le_norm.trans_lt hy
  ext A ha
  rw [Measure.restrict_apply ha,smul_apply,smul_eq_mul,Measure.map_apply hq ha,
    Measure.restrict_apply (ha.preimage hq)]
  have iden := average Γ ν μ hc (ha.inter measurableSet_ball) measurableSet_ball
    inter_subset_right (Subset.refl _)
  have iden' := average Γ ν μ hc measurableSet_ball (ha.inter measurableSet_ball)
    (Subset.refl _) inter_subset_right
  rw [hd] at iden'
  rw [preimage_inter,inter_assoc,hd] at iden
  have eq := iden'.symm.trans ((lintegral_congr fun y =>
    exchange Γ μ measurableSet_ball (ha.inter measurableSet_ball) y).trans iden)
  have pos := (measure_ball_pos ν (0 : E) hr).ne'
  have fin : ν D ≠ ∞ := measure_ball_lt_top.ne
  calc
    _ = (ν D * μ (A ∩ B)) / ν D := by rw [ENNReal.div_eq_inv_mul, ← mul_assoc, ENNReal.inv_mul_cancel pos fin, one_mul]
    _ = _ := by rw [eq,ENNReal.div_eq_inv_mul,ENNReal.div_eq_inv_mul]; ac_rfl

variable [IsClosed (Γ : Set E)]

theorem integrable_radial_iff (hc : Chart Γ R) (hr : 0 < R) {f : ℝ → ℝ} (hf : Measurable f) :
    IntegrableOn (fun x : E ⧸ Γ => f ‖x‖) B μ ↔ IntegrableOn (fun y : E => f ‖y‖) D ν := by
  have hq : Measurable q := QuotientAddGroup.continuous_mk.measurable
  have pos := ENNReal.div_pos (measure_ball_pos μ (0 : E ⧸ Γ) hr).ne'
    (measure_ball_lt_top (μ := ν) (x := 0) (r := R)).ne
  have fin := ENNReal.div_ne_top (measure_ball_lt_top (μ := μ) (x := 0) (r := R)).ne
    (measure_ball_pos ν (0 : E) hr).ne'
  rw [IntegrableOn,restrict_eq Γ ν μ hc hr,integrable_smul_measure pos.ne' fin,
    integrable_map_measure (g := fun x : E ⧸ Γ => f ‖x‖) ((hf.comp measurable_norm).aestronglyMeasurable) hq.aemeasurable]
  apply integrable_congr
  filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
  rw [mem_ball,dist_zero_right] at hy
  exact congrArg f (hc y (by linarith))
theorem integral_radial (hc : Chart Γ R) (hr : 0 < R) {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ x in B, f ‖x‖ ∂μ) =
      (μ B / ν D).toReal * ∫ y in D, f ‖y‖ ∂ν := by
  have hq : Measurable q := QuotientAddGroup.continuous_mk.measurable
  rw [restrict_eq Γ ν μ hc hr,integral_smul_measure,
    integral_map hq.aemeasurable (f := fun x : E ⧸ Γ => f ‖x‖) (hf.comp measurable_norm).aestronglyMeasurable,
    smul_eq_mul]
  congr 1
  refine setIntegral_congr_fun measurableSet_ball ?_
  intro y hy
  rw [mem_ball,dist_zero_right] at hy
  exact congrArg f (hc y (by linarith))

omit [ProperSpace E] in
/-- Polar formula for balls with an arbitrary additive Haar volume. -/
theorem integral_ball [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    (hr : 0 < R) (f : ℝ → ℝ) :
    (∫ y in D, f ‖y‖ ∂ν) =
      Module.finrank ℝ E • ν.real (ball 0 1) •
        (∫ r in (0 : ℝ)..R, r ^ (Module.finrank ℝ E - 1) * f r) := by
  rw [← integral_indicator measurableSet_ball]
  have eq : (D).indicator (fun y => f ‖y‖) = fun y => (Iio R).indicator f ‖y‖ := by
    ext y
    simp [indicator]
  rw [eq,integral_fun_norm_addHaar ν ((Iio R).indicator f),intervalIntegral.integral_of_le hr.le,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  congr 2
  have e : (fun r : ℝ => r^(Module.finrank ℝ E - 1) • (Iio R).indicator f r) =
      (Iio R).indicator (fun r => r^(Module.finrank ℝ E - 1) * f r) := by
    ext r
    by_cases h : r < R <;> simp [indicator,h]
  rw [e,integral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio,
    inter_comm]
  rfl
include ν in
theorem null_singleton [NullSingletonClass ν] (hc : Chart Γ R) (hr : 0 < R) :
    NullSingletonClass μ := by
  have hq : Measurable q := QuotientAddGroup.continuous_mk.measurable
  have aux : μ {0} = 0 := by
    have eq := congrArg (fun τ : Measure (E ⧸ Γ) => τ {0}) (restrict_eq Γ ν μ hc hr)
    rw [Measure.restrict_apply (measurableSet_singleton _),
      inter_eq_self_of_subset_left (singleton_subset_iff.mpr (mem_ball_self hr)),
      smul_apply,smul_eq_mul,Measure.map_apply hq (measurableSet_singleton _),
      Measure.restrict_apply ((measurableSet_singleton _).preimage hq)] at eq
    have sub : q ⁻¹' {0} ∩ D ⊆ ({0} : Set E) := by
      intro y hy
      have h : (y : E ⧸ Γ) = 0 := hy.1
      have t := mem_ball.mp hy.2
      rw [dist_zero_right] at t
      exact norm_eq_zero.mp ((hc y (by linarith)).symm.trans (by rw [h,norm_zero]))
    rwa [measure_mono_null sub (measure_singleton _),mul_zero] at eq
  constructor
  intro x
  have e := (measurePreserving_sub_right μ x).measure_preimage
    ((measurableSet_singleton 0).nullMeasurableSet)
  rw [show (fun y => y - x) ⁻¹' {0} = {x} by ext y; simp [sub_eq_zero]] at e
  exact e.trans aux

end LCMA.SmallQuotientBall
