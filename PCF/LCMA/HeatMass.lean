module

public import PCF.LCMA.HeatEquation
import Kahler.CompactIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Mass and low-frequency bounds in Tian–Zheng, Lemma 4.1

Integrating the heat equation in its own probability volume gives
conservation of mass. Applying Harnack to the square of the initial
datum costs a single factor of the Harnack constant.
-/
@[expose] public section
namespace PCF.LCMA
open Kahler Set MeasureTheory

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X]
  [Fintype κ] [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
  {a : ComplexCover ι κ X} {k : a.Potential} {Q : ℝ → Markov X} {s : ℝ}
  (heat : HeatEquation Q k s) (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
  (z : C(X, ℝ)) (hz : a.Twice z)

include heat w hz

/-- The time derivative is needed only in the interior of the interval. -/
theorem HeatEquation.mass {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    (∫ x, (Q t).op z x ∂k.probability ν) = ∫ x, z x ∂k.probability ν := by
  let u (r : ℝ) (x : X) := (Q r).op z x
  have d (r : ℝ) (hr : r ∈ Ioo 0 t) (x : X) :
      HasDerivAt (fun j => u j x) (s * k.laplacian (u r) x) r := by
    have lt := hr.2.trans_le ht.2
    exact (heat.time z hz r ⟨hr.1,lt.le⟩ x).hasDerivAt (Icc_mem_nhds hr.1 lt)
  have eq : (∫ x, u 0 x ∂k.probability ν) = ∫ x, u t x ∂k.probability ν := by
    refine TimeIntegral.integral_eq_of_speed ht.1
      ((heat.cont z hz).mono (prod_mono (Icc_subset_Icc_right ht.2) Subset.rfl))
      ?_ (fun r hr x => (d r hr x).differentiableAt) ?_
    · refine ((continuousOn_const (c := s)).mul ((heat.laplace z hz).mono
        (prod_mono (Ioo_subset_Ioo_right ht.2) Subset.rfl))).congr ?_
      exact fun p hp => (d p.1 hp.1 p.2).deriv
    · intro r hr
      have e : TimeIntegral.speed u r = fun x => s * k.laplacian (u r) x :=
        funext fun x => (d r hr x).deriv
      rw [e,integral_const_mul,k.mean_lap w ν (heat.space z hz r ⟨hr.1,hr.2.le.trans ht.2⟩),mul_zero]
  simpa only [u, heat.initial] using eq.symm

private theorem HeatEquation.mass_sq {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    (∫ x, (Q t).op (z^2) x ∂k.probability ν) = ∫ x, z x^2 ∂k.probability ν := by
  have hsq : a.Twice (z^2 : C(X,ℝ)) := by
    intro i
    simpa only [Function.comp_def, pow_apply] using (hz i).pow 2
  simpa only [pow_apply] using heat.mass w ν (z^2) hsq ht

/-- Jensen's inequality and conservation of mass give L² contraction. -/
theorem HeatEquation.square {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    (∫ x, ((Q t).op z x)^2 ∂k.probability ν) ≤ ∫ x, z x^2 ∂k.probability ν := by
  refine le_trans ?_ (heat.mass_sq w ν z hz ht).le
  exact integral_mono
    ((((Q t).op z).continuous.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    (((Q t).op (z^2)).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) ((Q t).jensen z)

/-- The local estimate also holds when S has zero measure. -/
theorem HeatEquation.pointwise {M : ℝ} (hm : 0 ≤ M) {S : Set X} (meas : MeasurableSet S)
    (x : X) (har : ∀ y ∈ S, ∀ f : C(X, ℝ), (∀ w, 0 ≤ f w) →
      (Q (1/2)).op f x ≤ M * (Q 1).op f y) :
    (k.probability ν).real S * ((Q (1/2)).op z x)^2 ≤ M * ∫ x, z x^2 ∂k.probability ν := by
  have nn (y : X) : 0 ≤ (z^2) y := by rw [pow_apply]; exact sq_nonneg _
  have hi : Integrable (fun y => M * (Q 1).op (z^2) y) (k.probability ν) :=
    (continuous_const.mul ((Q 1).op (z^2)).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have bound := setIntegral_mono_on (integrable_const (((Q (1/2)).op z x)^2)).integrableOn
    hi.integrableOn meas (fun y hy => ((Q (1/2)).jensen z x).trans (har y hy (z^2) nn))
  rw [setIntegral_const,smul_eq_mul] at bound
  refine (bound.trans (setIntegral_le_integral hi
    (ae_of_all _ fun y => mul_nonneg hm ((Q 1).nonneg _ nn y)))).trans_eq ?_
  rw [integral_const_mul, heat.mass_sq w ν z hz ⟨zero_lt_one,le_rfl⟩]

end PCF.LCMA
