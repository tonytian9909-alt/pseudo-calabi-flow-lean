module

public import Kahler.GreenCharts
public import Kahler.RealFlux
import Mathlib.Tactic.Ring

/-! # Localization in an open coordinate domain

No regularity outside U is imposed on the parametrization, the
observable, or the components of the flux. Only the pulled-back cutoff
is extended by zero. Its compact support lies inside U, so products
with the cutoff are locally zero at every point of the complement.
-/
@[expose] public section
noncomputable section
namespace Kahler
open MeasureTheory Measure Set Filter
open scoped Topology

variable {M E ι κ : Type*} [MeasurableSpace M] [TopologicalSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ]
  {μ : Measure M} {u lap pair χ err : M → ℝ} {v : κ → E}
  {U : Set E} {w a : E → ℝ} {V : κ → E → ℝ}

namespace Green

/-- C¹ on an open set and zero in a neighborhood of its complement
implies C¹ on the whole coordinate space. -/
private theorem extend {n : WithTop ℕ∞} (ho : IsOpen U) (ha : ContDiffOn ℝ n a U)
    (hs : tsupport a ⊆ U) : ContDiff ℝ n a := by
  refine contDiff_iff_contDiffAt.mpr fun y => ?_
  by_cases hy : y ∈ U
  · exact ha.contDiffAt (ho.mem_nhds hy)
  · exact (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp (mt (@hs y) hy))

private theorem continuous_extend (ho : IsOpen U) (ha : ContinuousOn a U)
    (hs : tsupport a ⊆ U) : Continuous a :=
  (extend ho (contDiffOn_zero.mpr ha) hs).continuous

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {ν : Measure E} [IsAddHaarMeasure ν]

/-- Integrate a compactly supported divergence over the open domain. -/
theorem integral_div_open (ho : IsOpen U) (v : κ → E) (V : κ → E → ℝ)
    (hv : ∀ j, ContDiffOn ℝ 1 (V j) U) (hc : ∀ j, HasCompactSupport (V j))
    (hs : ∀ j, tsupport (V j) ⊆ U) :
    (∫ y in U, ∑ j, fderiv ℝ (V j) y (v j) ∂ν) = 0 := by
  have h := of_flux (ν := ν) v V (contDiff_const (c := (0:ℝ)))
    (fun j => extend ho (hv j) (hs j)) hc
    (fun _ => 1) (fun _ => 0) (fun _ => hasDerivAt_const _ _) continuous_const
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · simpa only [one_mul, zero_mul, integral_zero, neg_zero] using h
  · intro y hy
    apply Finset.sum_eq_zero
    intro j _
    have he := notMem_tsupport_iff_eventuallyEq.mp (mt (@hs j y) hy)
    rw [he.fderiv_eq, fderiv_zero]
    rfl

/-- Scalar testing on an open domain. The test derivative is needed only
at the observed values. Each flux component has support compactly
contained in U. Neither a nor V has to be regular off U. -/
theorem of_open_flux (ho : IsOpen U) (v : κ → E) (V : κ → E → ℝ)
    (ha : ContDiffOn ℝ 1 a U) (hv : ∀ j, ContDiffOn ℝ 1 (V j) U)
    (hc : ∀ j, HasCompactSupport (V j)) (hs : ∀ j, tsupport (V j) ⊆ U)
    (f df : ℝ → ℝ) (hf : ∀ y ∈ U, HasDerivAt f (df (a y)) (a y))
    (hdf : ContinuousOn (df ∘ a) U) :
    (∫ y in U, f (a y) * (∑ j, fderiv ℝ (V j) y (v j)) ∂ν) =
      -∫ y in U, df (a y) * (∑ j, fderiv ℝ a y (v j) * V j y) ∂ν := by
  have hda := ha.continuousOn_fderiv_of_isOpen ho le_rfl
  have hd (y : E) (hy : y ∈ U) := (hf y hy).comp_hasFDerivAt y
    (((ha.contDiffAt (ho.mem_nhds hy)).differentiableAt one_ne_zero).hasFDerivAt)
  have ht : ContDiffOn ℝ 1 (f ∘ a) U :=
    ho.contDiffOn_iff.mpr fun _ hy =>
      contDiffAt_one_iff.mpr ⟨_, U, ho.mem_nhds hy, hdf.smul hda, hd⟩
  have left (j : κ) : Integrable (fun y => f (a y) * fderiv ℝ (V j) y (v j)) ν :=
    (continuous_extend ho (ht.continuousOn.mul
      (((hv j).continuousOn_fderiv_of_isOpen ho le_rfl).clm_apply continuousOn_const))
      (tsupport_mul_subset_right.trans ((tsupport_fderiv_apply_subset ℝ _).trans (hs j)))
    ).integrable_of_hasCompactSupport ((hc j).fderiv_apply ℝ (v j)).mul_left
  have right (j : κ) : Integrable (fun y => df (a y) * (fderiv ℝ a y (v j) * V j y)) ν :=
    (continuous_extend ho (hdf.mul ((hda.clm_apply continuousOn_const).mul (hv j).continuousOn))
      (tsupport_mul_subset_right.trans (tsupport_mul_subset_right.trans (hs j)))
    ).integrable_of_hasCompactSupport (hc j).mul_left.mul_left
  have hl : IntegrableOn (fun y => f (a y) * ∑ j, fderiv ℝ (V j) y (v j)) U ν := by
    simp only [Finset.mul_sum]
    exact (integrable_finsetSum _ (fun j _ => left j)).integrableOn
  have hr : IntegrableOn (fun y => df (a y) * ∑ j, fderiv ℝ a y (v j) * V j y) U ν := by
    simp only [Finset.mul_sum]
    exact (integrable_finsetSum _ (fun j _ => right j)).integrableOn
  rw [← add_eq_zero_iff_eq_neg, ← integral_add hl hr]
  refine Eq.trans ?_ (integral_div_open (ν := ν) ho v (fun j => (f ∘ a) * V j)
    (fun j => ht.mul (hv j)) (fun j => (hc j).mul_left)
    (fun j => tsupport_mul_subset_right.trans (hs j)))
  apply setIntegral_congr_fun ho.measurableSet
  intro y hy
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have dv := ((hv j).contDiffAt (ho.mem_nhds hy)).differentiableAt one_ne_zero
  rw [((hd y hy).mul dv.hasFDerivAt).fderiv]
  change _ = f (a y) * fderiv ℝ (V j) y (v j) + V j y * (df (a y) * fderiv ℝ a y (v j))
  ring

end Green

variable [MeasurableSpace E] {ν : Measure E}

/-- Local coordinate data on U. The pulled-back cutoff is extended by
zero before taking topological support. All differentiability and
volume requirements concern U alone. -/
structure OpenFluxChart (μ : Measure M) (ν : Measure E) (u lap pair χ err : M → ℝ)
    (v : κ → E) where
  U : Set E
  isOpen : IsOpen U
  region : Set M
  param : E → M
  cont : ContinuousOn param U
  ρ : E → ℝ
  meas : AEMeasurable ρ (ν.restrict U)
  nonneg : ∀ y ∈ U, 0 ≤ ρ y
  volume : μ.restrict region =
    ((ν.restrict U).withDensity fun y => ENNReal.ofReal (ρ y)).map param
  outside : ∀ x ∉ region, χ x = 0 ∧ err x = 0
  cutoff : ContDiffOn ℝ 1 (χ ∘ param) U
  compact : HasCompactSupport (U.indicator (χ ∘ param))
  interior : tsupport (U.indicator (χ ∘ param)) ⊆ U
  observable : ContDiffOn ℝ 1 (u ∘ param) U
  V : κ → E → ℝ
  smooth : ∀ j, ContDiffOn ℝ 1 (V j) U
  divergence : ∀ y ∈ U, ∑ j, fderiv ℝ (V j) y (v j) = ρ y * lap (param y)
  along : ∀ y ∈ U, ∑ j, fderiv ℝ (u ∘ param) y (v j) * V j y = ρ y * pair (param y)
  error : ∀ y ∈ U, ∑ j, fderiv ℝ (χ ∘ param) y (v j) * V j y = ρ y * err (param y)

namespace OpenFluxChart
variable (c : OpenFluxChart μ ν u lap pair χ err v)

/-- Localized components, with no dependence on values outside U. -/
def localV (j : κ) : E → ℝ := c.U.indicator (χ ∘ c.param) * c.V j

theorem localV_eq (j : κ) {y : E} (hy : y ∈ c.U) :
    c.localV j =ᶠ[𝓝 y] (χ ∘ c.param) * c.V j :=
  (eqOn_indicator.eventuallyEq_of_mem (c.isOpen.mem_nhds hy)).mul (EventuallyEq.rfl)

theorem localV_smooth (j : κ) : ContDiffOn ℝ 1 (c.localV j) c.U :=
  c.isOpen.contDiffOn_iff.mpr fun _ hy =>
    ((c.cutoff.mul (c.smooth j)).contDiffAt (c.isOpen.mem_nhds hy)).congr_of_eventuallyEq
      (c.localV_eq j hy)

theorem div_cutoff {y : E} (hy : y ∈ c.U) :
    (∑ j, fderiv ℝ (c.localV j) y (v j)) =
      c.ρ y * (χ (c.param y) * lap (c.param y) + err (c.param y)) := by
  have h (j : κ) : fderiv ℝ (c.localV j) y (v j) =
      χ (c.param y) * fderiv ℝ (c.V j) y (v j) +
        fderiv ℝ (χ ∘ c.param) y (v j) * c.V j y := by
    rw [(c.localV_eq j hy).fderiv_eq,
      fderiv_mul ((c.cutoff.contDiffAt (c.isOpen.mem_nhds hy)).differentiableAt one_ne_zero)
        (((c.smooth j).contDiffAt (c.isOpen.mem_nhds hy)).differentiableAt one_ne_zero),
      mul_comm _ (c.V j y)]
    rfl
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, c.divergence y hy, c.error y hy]
  ring

theorem along_cutoff {y : E} (hy : y ∈ c.U) :
    (∑ j, fderiv ℝ (u ∘ c.param) y (v j) * c.localV j y) =
      c.ρ y * (χ (c.param y) * pair (c.param y)) := by
  rw [mul_left_comm, ← c.along y hy, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(c.localV_eq j hy).eq_of_nhds, Pi.mul_apply, Function.comp_apply, mul_left_comm]

variable [BorelSpace M] [BorelSpace E]

theorem integral {b : M → ℝ} (hb : Continuous b) (hs : ∀ x ∉ c.region, b x = 0) :
    (∫ x, b x ∂μ) = ∫ y in c.U, c.ρ y * b (c.param y) ∂ν := by
  have hp := c.cont.aemeasurable (μ := ν) c.isOpen.measurableSet
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hs, c.volume,
    integral_map (hp.mono_ac (withDensity_absolutelyContinuous _ _)) hb.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀ c.meas.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply setIntegral_congr_fun c.isOpen.measurableSet
  intro y hy
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (c.nonneg y hy)]

include c in
theorem localized [FiniteDimensional ℝ E] [IsAddHaarMeasure ν]
    (cu : Continuous u) (cl : Continuous lap) (cp : Continuous pair)
    (cc : Continuous χ) (ce : Continuous err) :
    Green μ u (fun x => χ x * lap x + err x) (fun x => χ x * pair x) := by
  intro f df hf hdf
  have cf : Continuous (f ∘ u) :=
    continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt.comp cu.continuousAt
  have h := Green.of_open_flux (ν := ν) c.isOpen v c.localV c.observable c.localV_smooth
    (fun _ => c.compact.mul_right) (fun _ => tsupport_mul_subset_left.trans c.interior)
    f df (fun y _ => hf (c.param y)) (hdf.comp_continuousOn c.cont)
  have hl := c.integral (cf.mul ((cc.mul cl).add ce)) (fun x hx => by
    simp only [Pi.mul_apply, Pi.add_apply, (c.outside x hx).1, (c.outside x hx).2,
      zero_mul, add_zero, mul_zero])
  have hr := c.integral (hdf.mul (cc.mul cp)) (fun x hx => by
    simp only [Pi.mul_apply, (c.outside x hx).1, zero_mul, mul_zero])
  simp only [Pi.mul_apply, Pi.add_apply, Function.comp_apply] at hl hr
  rw [hl, hr]
  refine Eq.trans ?_ (h.trans (congrArg Neg.neg ?_))
  · apply setIntegral_congr_fun c.isOpen.measurableSet
    intro y hy
    simp only [c.div_cutoff hy, Function.comp_apply, mul_left_comm]
  · apply setIntegral_congr_fun c.isOpen.measurableSet
    intro y hy
    simp only [c.along_cutoff hy, Function.comp_apply, mul_left_comm]

end OpenFluxChart

/-- Open-domain version of `Green.of_charts`. -/
theorem Green.of_open_charts [BorelSpace M] [BorelSpace E] [FiniteDimensional ℝ E]
    [CompactSpace M] [IsFiniteMeasure μ] [IsAddHaarMeasure ν]
    [Fintype ι] {w e : ι → M → ℝ} {dirs : ι → κ → E}
    (charts : ∀ i, OpenFluxChart μ ν u lap pair (w i) (e i) (dirs i))
    (cu : Continuous u) (cl : Continuous lap) (cp : Continuous pair)
    (cw : ∀ i, Continuous (w i)) (ce : ∀ i, Continuous (e i))
    (one : ∀ x, ∑ i, w i x = 1)
    (curves : ∀ x, ∃ γ : ℝ → M, γ 0 = x ∧ ∀ i, HasDerivAt (w i ∘ γ) (e i x) 0) :
    Green μ u lap pair := by
  exact Green.of_localized (fun i => (charts i).localized cu cl cp (cw i) (ce i))
    cu cl cp cw ce one curves

open ComplexHessian MatrixCalculus
open scoped Matrix.Norms.Operator

namespace RealFlux

variable (X Y : ι → E) [Fintype ι]

/-- Row-divergence cancellation needed only on the coordinate domain. -/
structure DensityOn (C : E → Matrix ι ι ℂ) (U : Set E) : Prop where
  smooth : ContDiffOn ℝ 1 C U
  zero : ∀ y ∈ U, ∀ j, (∑ i, dz (X i) (Y i) (fun z => C z j i) y) = 0

variable [DecidableEq ι] {p q : E → ℂ}

omit [MeasurableSpace E] in
theorem DensityOn.of_cofactor (ho : IsOpen U) (hp : ContDiffOn ℝ 3 p U)
    (hg : ∀ y ∈ U, IsUnit (gram X Y p y).det) :
    DensityOn X Y (cofactor (gram X Y p)) U := by
  have h {y : E} (hy : y ∈ U) := hp.contDiffAt (ho.mem_nhds hy)
  exact ⟨ho.contDiffOn_iff.mpr fun y hy =>
    contDiffAt_cofactor (contDiff_gram X Y (h hy) (by norm_num)) (hg y hy),
    fun y hy => dz_cofactor X Y (h hy) (hg y hy)⟩

omit [MeasurableSpace E] in
theorem DensityOn.of_mixedCofactor (ho : IsOpen U) (hp : ContDiffOn ℝ 3 p U)
    (hq : ContDiffOn ℝ 3 q U) (hg : ∀ y ∈ U, IsUnit (gram X Y p y).det) :
    DensityOn X Y (mixedCofactor (gram X Y p) (gram X Y q)) U := by
  have h {y : E} (hy : y ∈ U) := hp.contDiffAt (ho.mem_nhds hy)
  have k {y : E} (hy : y ∈ U) := hq.contDiffAt (ho.mem_nhds hy)
  exact ⟨ho.contDiffOn_iff.mpr fun y hy =>
    contDiffAt_mixedCofactor (contDiff_gram X Y (h hy) (by norm_num))
      (contDiff_gram X Y (k hy) (by norm_num)) (hg y hy),
    fun y hy => dz_mixedCofactor X Y (h hy) (k hy) (hg y hy)⟩

end RealFlux

/-- A complex Hessian chart for a real weight a and a density C.
Scalar identifications use only the original fixed coordinates on U. -/
def OpenFluxChart.of_hessian [Fintype ι] {X Y : ι → E} {C : E → Matrix ι ι ℂ} {f : E → ℂ}
    (ho : IsOpen U) (region : Set M) (param : E → M) (cont : ContinuousOn param U)
    (ρ : E → ℝ) (meas : AEMeasurable ρ (ν.restrict U)) (nonneg : ∀ y ∈ U, 0 ≤ ρ y)
    (volume : μ.restrict region =
      ((ν.restrict U).withDensity fun y => ENNReal.ofReal (ρ y)).map param)
    (outside : ∀ x ∉ region, χ x = 0 ∧ err x = 0)
    (cutoff : ContDiffOn ℝ 1 (χ ∘ param) U)
    (compact : HasCompactSupport (U.indicator (χ ∘ param)))
    (interior : tsupport (U.indicator (χ ∘ param)) ⊆ U)
    (observable : ContDiffOn ℝ 1 (u ∘ param) U)
    (hC : RealFlux.DensityOn X Y C U) (hf : ContDiffOn ℝ 2 f U) (ha : ContDiffOn ℝ 1 a U)
    (hl : ∀ y ∈ U, a y * (C y * gram X Y f y).trace.re + RealFlux.pair X Y C f a y =
      ρ y * lap (param y))
    (hp : ∀ y ∈ U, a y * RealFlux.pair X Y C f (u ∘ param) y = ρ y * pair (param y))
    (he : ∀ y ∈ U, a y * RealFlux.pair X Y C f (χ ∘ param) y = ρ y * err (param y)) :
    OpenFluxChart μ ν u lap pair χ err (RealFlux.dirs X Y) where
  U := U
  isOpen := ho
  region := region
  param := param
  cont := cont
  ρ := ρ
  meas := meas
  nonneg := nonneg
  volume := volume
  outside := outside
  cutoff := cutoff
  compact := compact
  interior := interior
  observable := observable
  V k := a * RealFlux.components (RealFlux.coeff X Y C f) k
  smooth k := ho.contDiffOn_iff.mpr fun _ hy =>
    (ha.contDiffAt (ho.mem_nhds hy)).mul (RealFlux.components_smooth_at
      (RealFlux.coeff_smooth_at X Y (hC.smooth.contDiffAt (ho.mem_nhds hy))
        (hf.contDiffAt (ho.mem_nhds hy))) k)
  divergence y hy := (RealFlux.divergence_weighted_at X Y
    (hC.smooth.contDiffAt (ho.mem_nhds hy)) (hf.contDiffAt (ho.mem_nhds hy))
    (hC.zero y hy) ((ha.contDiffAt (ho.mem_nhds hy)).differentiableAt one_ne_zero)).trans
      (hl y hy)
  along y hy := (RealFlux.along_weighted X Y
    ((observable.contDiffAt (ho.mem_nhds hy)).differentiableAt one_ne_zero) C f a).trans (hp y hy)
  error y hy := (RealFlux.along_weighted X Y
    ((cutoff.contDiffAt (ho.mem_nhds hy)).differentiableAt one_ne_zero) C f a).trans (he y hy)

end Kahler
