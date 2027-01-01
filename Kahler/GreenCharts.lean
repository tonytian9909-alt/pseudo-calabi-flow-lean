module

public import Kahler.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Ring

/-! # Green's formula by localization

Use a finite set of charts parametrized by a whole vector space, as for
open balls reparametrized by Euclidean space. The cutoff has compact
support in each parametrization. Derivatives of the cutoffs cancel in
the global sum because the same vector field acts on all of them.
-/
@[expose] public section
noncomputable section
namespace Kahler
open MeasureTheory Measure Set

variable {X E ι κ : Type*} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Fintype κ]
  {μ : Measure X} {ν : Measure E} {u lap pair χ err : X → ℝ} {v : κ → E}

/-- Data of a chart adapted to one flux. The components V contain the
density ρ, but not the cutoff χ. The field err is the derivative of χ
along the global vector field. No integral test against u is assumed. -/
structure FluxChart (μ : Measure X) (ν : Measure E) (u lap pair χ err : X → ℝ)
    (v : κ → E) where
  region : Set X
  param : E → X
  cont : Continuous param
  ρ : E → ℝ
  meas : Measurable ρ
  nonneg : ∀ y, 0 ≤ ρ y
  volume : μ.restrict region = (ν.withDensity fun y => ENNReal.ofReal (ρ y)).map param
  outside : ∀ x ∉ region, χ x = 0 ∧ err x = 0
  cutoff : ContDiff ℝ 1 (χ ∘ param)
  compact : HasCompactSupport (χ ∘ param)
  observable : ContDiff ℝ 1 (u ∘ param)
  V : κ → E → ℝ
  smooth : ∀ j, ContDiff ℝ 1 (V j)
  divergence : ∀ y, ∑ j, fderiv ℝ (V j) y (v j) = ρ y * lap (param y)
  along : ∀ y, ∑ j, fderiv ℝ (u ∘ param) y (v j) * V j y = ρ y * pair (param y)
  error : ∀ y, ∑ j, fderiv ℝ (χ ∘ param) y (v j) * V j y = ρ y * err (param y)

namespace FluxChart
variable (c : FluxChart μ ν u lap pair χ err v)

omit [FiniteDimensional ℝ E] in
theorem integral {a : X → ℝ} (ha : Continuous a) (hs : ∀ x ∉ c.region, a x = 0) :
    (∫ x, a x ∂μ) = ∫ y, c.ρ y * a (c.param y) ∂ν := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hs, c.volume,
    integral_map c.cont.measurable.aemeasurable ha.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul c.meas.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (c.nonneg _)]

omit [BorelSpace X] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Differentiating the localized flux produces exactly one derivative
of the cutoff. -/
theorem div_cutoff (y : E) :
    (∑ j, fderiv ℝ ((χ ∘ c.param) * c.V j) y (v j)) =
      c.ρ y * (χ (c.param y) * lap (c.param y) + err (c.param y)) := by
  have h (j : κ) : fderiv ℝ ((χ ∘ c.param) * c.V j) y (v j) =
      χ (c.param y) * fderiv ℝ (c.V j) y (v j) +
        fderiv ℝ (χ ∘ c.param) y (v j) * c.V j y := by
    rw [fderiv_mul (c.cutoff.differentiable one_ne_zero y)
      ((c.smooth j).differentiable one_ne_zero y), mul_comm _ (c.V j y)]
    rfl
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, c.divergence, c.error]
  ring

include c in
theorem localized [IsAddHaarMeasure ν] (cu : Continuous u) (cl : Continuous lap)
    (cp : Continuous pair) (cc : Continuous χ) (ce : Continuous err) :
    Green μ u (fun x => χ x * lap x + err x) (fun x => χ x * pair x) := by
  intro f df hf hdf
  have cf : Continuous (f ∘ u) :=
    continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt.comp cu.continuousAt
  have h := Green.of_flux (ν := ν) v (fun j => (χ ∘ c.param) * c.V j)
    c.observable (fun j => c.cutoff.mul (c.smooth j)) (fun _ => c.compact.mul_right)
    f df (fun y => hf (c.param y)) (hdf.comp c.cont)
  have along (y : E) : (∑ j, fderiv ℝ (u ∘ c.param) y (v j) *
       ((χ ∘ c.param) * c.V j) y) = c.ρ y * (χ (c.param y) * pair (c.param y)) := by
    rw [mul_left_comm, ← c.along, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Pi.mul_apply, Function.comp_apply, mul_left_comm]
  have hl := c.integral (cf.mul ((cc.mul cl).add ce)) (fun x hx => by
    simp only [Pi.mul_apply, Pi.add_apply, (c.outside x hx).1, (c.outside x hx).2,
      zero_mul, add_zero, mul_zero])
  have hr := c.integral (hdf.mul (cc.mul cp)) (fun x hx => by
    simp only [Pi.mul_apply, (c.outside x hx).1, zero_mul, mul_zero])
  simp only [Pi.mul_apply, Pi.add_apply, Function.comp_apply] at hl hr
  rw [hl, hr]
  simp only [c.div_cutoff, along, Function.comp_apply] at h
  simpa only [mul_left_comm, mul_comm, mul_assoc] using h

end FluxChart

/-- Sum the local Green identities. At each x the directional derivatives
of the cutoffs can be computed along a common curve through x. This is
enough to cancel them by differentiating the partition of unity. -/
theorem Green.of_localized [CompactSpace X] [IsFiniteMeasure μ]
    [Fintype ι] {w e : ι → X → ℝ}
    (localTests : ∀ i, Green μ u (fun x => w i x * lap x + e i x) (fun x => w i x * pair x))
    (cu : Continuous u) (cl : Continuous lap) (cp : Continuous pair)
    (cw : ∀ i, Continuous (w i)) (ce : ∀ i, Continuous (e i))
    (one : ∀ x, ∑ i, w i x = 1)
    (curves : ∀ x, ∃ γ : ℝ → X, γ 0 = x ∧ ∀ i, HasDerivAt (w i ∘ γ) (e i x) 0) :
    Green μ u lap pair := by
  have zero (x : X) : ∑ i, e i x = 0 := by
    obtain ⟨γ, _, hd⟩ := curves x
    have h := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hd i)
    simp only [Function.comp_apply, one] at h
    exact h.unique (hasDerivAt_const _ _)
  intro f df hf hdf
  have cf : Continuous (f ∘ u) :=
    continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt.comp cu.continuousAt
  have h (i : ι) := localTests i f df hf hdf
  have h₁ (i : ι) : Integrable (fun x => f (u x) * (w i x * lap x + e i x)) μ :=
    (cf.mul (((cw i).mul cl).add (ce i))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h₂ (i : ι) : Integrable (fun x => df (u x) * (w i x * pair x)) μ :=
    (hdf.mul ((cw i).mul cp)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => h i)
  rw [← integral_finsetSum _ (fun i _ => h₁ i), Finset.sum_neg_distrib,
    ← integral_finsetSum _ (fun i _ => h₂ i)] at hs
  simpa only [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, zero, one,
    add_zero, one_mul] using hs

/-- Assemble Green identities from charts parametrized on the whole space. -/
theorem Green.of_charts [CompactSpace X] [IsFiniteMeasure μ] [IsAddHaarMeasure ν]
    [Fintype ι] {w e : ι → X → ℝ} {dirs : ι → κ → E}
    (charts : ∀ i, FluxChart μ ν u lap pair (w i) (e i) (dirs i))
    (cu : Continuous u) (cl : Continuous lap) (cp : Continuous pair)
    (cw : ∀ i, Continuous (w i)) (ce : ∀ i, Continuous (e i))
    (one : ∀ x, ∑ i, w i x = 1)
    (curves : ∀ x, ∃ γ : ℝ → X, γ 0 = x ∧ ∀ i, HasDerivAt (w i ∘ γ) (e i x) 0) :
    Green μ u lap pair := by
  exact Green.of_localized (fun i => (charts i).localized cu cl cp (cw i) (ce i))
    cu cl cp cw ce one curves

end Kahler
