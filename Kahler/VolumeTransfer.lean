module

public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! # Pulling a change of volume through a chart

The chart is measurable only almost everywhere on its domain. The region
on the target need not be measurable, since the change of volume has a
positive finite density and can be inverted.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Measure
open scoped ENNReal

variable {M V : Type*} [MeasurableSpace M] [MeasurableSpace V]
  {μ : Measure M} {ν : Measure V}

/-- Restriction commutes with a strictly positive, finite change of density.
The reverse inequality follows from applying the forward one to the inverse. -/
theorem restrict_positive_density (s : Set M) {g : M → ℝ≥0∞} (hg : Measurable g)
    (h₀ : ∀ x, g x ≠ 0) (h₁ : ∀ x, g x ≠ ∞) :
    (μ.withDensity g).restrict s = (μ.restrict s).withDensity g := by
  have le (m : Measure M) (d : M → ℝ≥0∞) :
      (m.restrict s).withDensity d ≤ (m.withDensity d).restrict s := by
    refine Measure.le_iff.mpr fun t ht => ?_
    rw [withDensity_apply _ ht, restrict_apply ht, restrict_restrict ht]
    exact withDensity_apply_le _ _
  have change (m : Measure M) :
      (m.withDensity g).withDensity (fun x => (g x)⁻¹) = m :=
    withDensity_inv_same hg (ae_of_all _ h₀) (ae_of_all _ h₁)
  refine le_antisymm ?_ (le μ g)
  have h := le (μ.withDensity g) (fun x => (g x)⁻¹)
  rw [change] at h
  have mono {m₁ m₂ : Measure M} (h : m₁ ≤ m₂) : m₁.withDensity g ≤ m₂.withDensity g := by
    refine Measure.le_iff.mpr fun t ht => ?_
    rw [withDensity_apply _ ht, withDensity_apply _ ht]
    exact lintegral_mono' (restrict_mono (Set.Subset.refl _) h) le_rfl
  have hi := mono h
  rw [← withDensity_mul _ hg.fun_inv hg, mul_comm, withDensity_mul _ hg hg.fun_inv, change] at hi
  exact hi

/-- The change of volume pulls back along an a.e. measurable parametrization. -/
theorem map_density {param : V → M} {g : M → ℝ≥0∞}
    (hp : AEMeasurable param ν) (hg : Measurable g) :
    (ν.map param).withDensity g = (ν.withDensity (g ∘ param)).map param := by
  have eq := hp.ae_eq_mk
  rw [Measure.map_congr eq, Measure.map_congr
    ((withDensity_absolutelyContinuous ν (g ∘ param)).ae_eq eq),
    withDensity_congr_ae (eq.fun_comp g)]
  ext s hs
  rw [withDensity_apply _ hs, Measure.map_apply hp.measurable_mk hs,
    withDensity_apply _ (hp.measurable_mk hs), setLIntegral_map hs hg hp.measurable_mk]
  rfl

/-- A reference-volume chart with density a becomes a chart for the moving
volume with density b. Only the equality on U is needed. -/
theorem restrict_map_density {region : Set M} {U : Set V} {param : V → M}
    {f : M → ℝ} {a b : V → ℝ}
    (hu : MeasurableSet U) (hp : AEMeasurable param (ν.restrict U)) (hf : Measurable f)
    (ha : AEMeasurable a (ν.restrict U))
    (hμ : μ.restrict region = ((ν.restrict U).withDensity fun y => ENNReal.ofReal (a y)).map param)
    (eq : ∀ y ∈ U, b y = Real.exp (f (param y)) * a y) :
    (μ.withDensity fun x => ENNReal.ofReal (Real.exp (f x))).restrict region =
      ((ν.restrict U).withDensity fun y => ENNReal.ofReal (b y)).map param := by
  have hg := hf.exp.ennreal_ofReal
  rw [restrict_positive_density region hg
    (fun _ => (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne') (fun _ => ENNReal.ofReal_ne_top),
    hμ, map_density (hp.mono_ac (withDensity_absolutelyContinuous _ _)) hg,
    ← withDensity_mul₀ ha.ennreal_ofReal (hg.comp_aemeasurable hp)]
  refine congrArg (Measure.map param) (withDensity_congr_ae ?_)
  filter_upwards [ae_restrict_mem hu] with y hy
  simp only [Pi.mul_apply, Function.comp_apply, eq y hy, ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact mul_comm _ _

end Kahler
