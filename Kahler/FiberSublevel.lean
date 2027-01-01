module

public import Mathlib.MeasureTheory.Integral.Prod

/-! # Fiber integrals on sublevel sets of the base

A measurable domain in a product need not be a rectangle. Comparing
its section integrals against those of a constant preserves the product
volume of the sublevel domain. This is the Fubini step in Tian–Zheng 5.15.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Set

variable {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
  {ν : Measure Y} {η : Measure Z} [SFinite ν] [SFinite η]
  {D : Set (Y × Z)} {F G : Y × Z → ℝ}

/-- Almost everywhere comparison after integration on each section of D.
Both integrands need only be integrable on D. -/
theorem setIntegral_le_of_ae_fiber (hD : MeasurableSet D)
    (hf : IntegrableOn F D (ν.prod η)) (hg : IntegrableOn G D (ν.prod η))
    (cmp : ∀ᵐ y ∂ν, (∫ z in {z | (y,z) ∈ D}, F (y,z) ∂η) ≤
      ∫ z in {z | (y,z) ∈ D}, G (y,z) ∂η) :
    (∫ x in D, F x ∂ν.prod η) ≤ ∫ x in D, G x ∂ν.prod η := by
  have fi := (integrable_indicator_iff hD).mpr hf
  have gi := (integrable_indicator_iff hD).mpr hg
  rw [← integral_indicator hD, ← integral_indicator hD, integral_prod _ fi, integral_prod _ gi]
  apply integral_mono_ae fi.integral_prod_left gi.integral_prod_left
  filter_upwards [cmp] with y hy
  simp_rw [← indicator_comp_right, integral_indicator (measurable_prodMk_left hD)]
  exact hy

variable {b : Y → ℝ} {C τ : ℝ}

/-- Keep the volume of the actual sublevel domain. The threshold may
have either sign and the fiber estimate is needed only below it. -/
theorem setIntegral_fiber_sublevel_sharp (hD : MeasurableSet D)
    (finite : (ν.prod η) D ≠ ⊤) (hb : Measurable b) (hf : IntegrableOn F D (ν.prod η))
    (hc : 0 ≤ C)
    (bound : ∀ᵐ y ∂ν, b y ≤ τ → (∫ z in {z | (y,z) ∈ D}, F (y,z) ∂η) ≤
      C * b y * η.real {z | (y,z) ∈ D}) :
    (∫ x in D ∩ {x | b x.1 ≤ τ}, F x ∂ν.prod η) ≤
      C * τ * (ν.prod η).real (D ∩ {x | b x.1 ≤ τ}) := by
  let E := D ∩ {x | b x.1 ≤ τ}
  have he : MeasurableSet E := hD.inter (measurableSet_le (hb.comp measurable_fst) measurable_const)
  have fe : (ν.prod η) E ≠ ⊤ := ne_top_of_le_ne_top finite (measure_mono inter_subset_left)
  rw [mul_comm (C * τ), ← smul_eq_mul, ← setIntegral_const]
  apply setIntegral_le_of_ae_fiber he (hf.mono_set inter_subset_left) (integrableOn_const fe)
  filter_upwards [bound] with y hy
  by_cases low : b y ≤ τ
  · have eq : {z | (y,z) ∈ E} = {z | (y,z) ∈ D} := by ext; simp [E,low]
    rw [eq,setIntegral_const,smul_eq_mul,mul_comm]
    exact (hy low).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left low hc)
      measureReal_nonneg)
  · simp [E,low]

/-- For a nonnegative threshold the right hand side admits the
coarser bound in terms of the entire domain. -/
theorem setIntegral_fiber_sublevel (hD : MeasurableSet D)
    (finite : (ν.prod η) D ≠ ⊤) (hb : Measurable b) (hf : IntegrableOn F D (ν.prod η))
    (hc : 0 ≤ C) (ht : 0 ≤ τ)
    (bound : ∀ᵐ y ∂ν, (∫ z in {z | (y,z) ∈ D}, F (y,z) ∂η) ≤
      C * b y * η.real {z | (y,z) ∈ D}) :
    (∫ x in D ∩ {x | b x.1 ≤ τ}, F x ∂ν.prod η) ≤ C * τ * (ν.prod η).real D := by
  exact (setIntegral_fiber_sublevel_sharp hD finite hb hf hc
    (τ := τ) (bound.mono fun _ h _ => h)).trans
    (mul_le_mul_of_nonneg_left (measureReal_mono inter_subset_left finite) (mul_nonneg hc ht))

/-- Nonnegativity allows the section bound to be verified by
integrating on the whole fiber, as for a power of a cutoff. -/
theorem setIntegral_fiber_sublevel_of_nonneg (hD : MeasurableSet D)
    (finite : (ν.prod η) D ≠ ⊤) (hb : Measurable b) (hf : Integrable F (ν.prod η))
    (nn : 0 ≤ᵐ[ν.prod η] F) (hc : 0 ≤ C) (ht : 0 ≤ τ)
    (bound : ∀ᵐ y ∂ν, (∫ z, F (y,z) ∂η) ≤ C * b y * η.real {z | (y,z) ∈ D}) :
    (∫ x in D ∩ {x | b x.1 ≤ τ}, F x ∂ν.prod η) ≤ C * τ * (ν.prod η).real D := by
  apply setIntegral_fiber_sublevel hD finite hb hf.integrableOn hc ht
  filter_upwards [bound,hf.prod_right_ae,Measure.ae_ae_of_ae_prod nn] with y hy iy ny
  exact (setIntegral_le_integral iy ny).trans hy

end Kahler
