module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! # Integrating an exact differential on a unit square

The derivative of the first component in t agrees with the derivative
of the second in s. Separate continuity and a bound on this derivative
suffice. No differentiability is required on the boundary.
-/
@[expose] public section
noncomputable section
namespace Kahler.Aubin
open Set MeasureTheory Filter
open scoped Topology

theorem square_integral {F G D : ℝ → ℝ → ℝ} {A B : ℝ}
    (hs : ∀ t ∈ Icc 0 1, ContinuousOn (F t) (Icc 0 1))
    (ht : ∀ s ∈ Ioo 0 1, ContinuousOn (fun t => F t s) (Icc 0 1))
    (hG : ∀ t ∈ Ioo 0 1, ContinuousOn (G t) (Icc 0 1))
    (he : ContinuousOn (fun t => G t 1 - G t 0) (Icc 0 1))
    (hF : ∀ t ∈ Icc 0 1, ∀ s ∈ Ioo 0 1, ‖F t s‖ ≤ A)
    (dF : ∀ t ∈ Ioo 0 1, ∀ s ∈ Ioo 0 1, HasDerivAt (fun r => F r s) (D t s) t)
    (dG : ∀ t ∈ Ioo 0 1, ∀ s ∈ Ioo 0 1, HasDerivAt (G t) (D t s) s)
    (hD : ∀ t ∈ Ioo 0 1, ∀ s ∈ Ioo 0 1, ‖D t s‖ ≤ B) :
    (∫ s in (0:ℝ)..1, F 1 s) - (∫ s in (0:ℝ)..1, F 0 s) =
      ∫ t in (0:ℝ)..1, G t 1 - G t 0 := by
  let μ := volume.restrict (Ioo (0:ℝ) 1)
  let E (t) := ∫ s, F t s ∂μ
  have ae : ∀ᵐ s ∂μ, s ∈ Ioo 0 1 := ae_restrict_mem measurableSet_Ioo
  have meas (t) (it : t ∈ Icc 0 1) : AEStronglyMeasurable (F t) μ :=
    ((hs t it).mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  have c : ContinuousOn E (Icc 0 1) :=
    continuousOn_of_dominated meas (fun t it => ae.mono (hF t it))
      (integrable_const A) (ae.mono ht)
  have d (t) (it : t ∈ Ioo 0 1) : HasDerivAt E (G t 1 - G t 0) t := by
    have near : Ioo (0:ℝ) 1 ∈ 𝓝 t := isOpen_Ioo.mem_nhds it
    have df : AEStronglyMeasurable (D t) μ :=
      (measurable_deriv (G t)).aestronglyMeasurable.congr (ae.mono fun s is =>
        (dG t it s is).deriv)
    have i : Integrable (F t) μ :=
      ((hs t (Ioo_subset_Icc_self it)).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    obtain ⟨j, de⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D)
      near (Eventually.mono near fun r ir => meas r (Ioo_subset_Icc_self ir)) i df
      (ae.mono fun s is r ir => hD r ir s is) (integrable_const B)
      (ae.mono fun s is r ir => dF r ir s is)
    have e := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      (hG _ it) (dG _ it) ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr j)
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at e
    rw [← e]
    exact de
  have endi : IntervalIntegrable (fun t => G t 1 - G t 0) volume 0 1 :=
    (show ContinuousOn _ (uIcc (0:ℝ) 1) by rwa [uIcc_of_le zero_le_one]).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one c d endi,
    intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]

end Kahler.Aubin
