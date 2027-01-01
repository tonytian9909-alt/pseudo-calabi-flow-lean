module

public import Kahler.GradientChartIntegral
public import Kahler.Sobolev.MorreyInterior
import Kahler.SpeedDual
import Mathlib.Tactic.NormNum

/-! # First-order moment bounds in a compact part of a chart

The metric controls the norm of chart velocities on the unit sphere.
The resulting comparison for differentials costs a factor √2 because
the geometric length is the norm of ∂f. The probability and chart Haar
integrals differ by the total volume and the reciprocal density.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MeasureTheory Metric Set

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} (b : a.Potential)

/-- Uniform comparison in any chart, including charts other than the
one selected at the point. No convexity of D is needed. -/
theorem chart_fderiv_le_length (i : κ) {D : Set (ι → ℂ)} (hd : IsCompact D)
    (sub : D ⊆ (a.e i).source) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : M → ℝ) (y : ι → ℂ), y ∈ D →
      DifferentiableAt ℝ (f ∘ a.e i) y →
      ‖fderiv ℝ (f ∘ a.e i) y‖ ≤ K * b.length f (a.e i y) := by
  have c : ContinuousOn (fun p : (ι → ℂ) × (ι → ℂ) => b.speed i p.1 p.2)
      (D ×ˢ sphere 0 1) := fun p hp =>
    (b.continuousAt_speed (sub hp.1) p.2).continuousWithinAt
  obtain ⟨C,hC⟩ := (hd.prod (isCompact_sphere 0 1)).bddAbove_image c
  have nn : 0 ≤ Real.sqrt 2 * max 0 C := mul_nonneg (Real.sqrt_nonneg _) (le_max_left _ _)
  refine ⟨_,nn,fun f y hy hf => ?_⟩
  have h := b.length_nonneg f (a.e i y)
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (mul_nonneg nn h) fun v hv => ?_
  have sv : b.speed i y v ≤ max 0 C :=
    (hC (mem_image_of_mem _ (mk_mem_prod hy (mem_sphere_zero_iff_norm.mpr hv)))).trans
      (le_max_right _ _)
  have pos := mul_nonneg (Real.sqrt_nonneg 2) h
  rw [Real.norm_eq_abs,mul_right_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_left sv pos)
  apply (b.speed_bound_iff_at (sub hy) hf pos).mpr
  rw [b.length_chart f (sub hy),b.localGradientSq_eq_chartNormSq]

variable [Fintype κ] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

/-- The factor multiplying the moment budget is fixed before the
budget and test function are chosen. It also covers nonintegral q. -/
theorem chart_firstBound_factor (i : κ) {D : Set (ι → ℂ)} (hd : IsCompact D)
    (sub : D ⊆ (a.e i).source) {q : ℝ} (hq : 0 ≤ q) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {B : ℝ} (f : M → ℝ), a.Twice f →
      (∫ x, |f x| ^ q ∂b.probability ν) ≤ B →
      (∫ x, b.length f x ^ q ∂b.probability ν) ≤ B →
      Morrey.FirstBound ν D q (L * B) (f ∘ a.e i) := by
  obtain ⟨δ,hδ,lower⟩ := hd.exists_forall_le' ((b.continuous_density i).mono sub)
    (fun y hy => b.density_pos i y (sub hy))
  obtain ⟨K,hK,cmp⟩ := b.chart_fderiv_le_length i hd sub
  let C := max 1 (K ^ q)
  have hC : 0 ≤ C := zero_le_one.trans (le_max_left _ _)
  have hL : 0 ≤ C / δ * (b.volume ν).real univ :=
    mul_nonneg (div_nonneg hC hδ.le) measureReal_nonneg
  refine ⟨_,hL,fun {B} f hf val grad => ⟨?_,?_⟩⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left val hL)
    refine b.chart_integral_le ν hd.measurableSet sub hC hδ lower
      ((a.continuous_test hf).abs.rpow_const fun _ => .inr hq)
      (fun _ => Real.rpow_nonneg (abs_nonneg _) _) (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
      (fun y _ => ?_)
    rw [Function.comp_apply,Real.norm_eq_abs]
    exact le_mul_of_one_le_left (Real.rpow_nonneg (abs_nonneg _) _) (le_max_left _ _)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left grad hL)
    have cl := b.continuous_length (f := f) fun j => (hf j).of_le (by decide)
    refine b.chart_integral_le ν hd.measurableSet sub hC hδ lower
      (cl.rpow_const fun _ => .inr hq) (fun x => Real.rpow_nonneg (b.length_nonneg f x) _)
      (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) (fun y hy => ?_)
    have df := ((hf i).contDiffAt ((a.e i).open_source.mem_nhds (sub hy))).differentiableAt
      (by decide)
    have nn := b.length_nonneg f (a.e i y)
    refine (Real.rpow_le_rpow (norm_nonneg _) (cmp f y hy df) hq).trans ?_
    rw [Real.mul_rpow hK nn]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg nn _)

/-- Fourth moments in the conventions used for the surface embedding. -/
theorem chart_firstBound (i : κ) {D : Set (ι → ℂ)} (hd : IsCompact D)
    (sub : D ⊆ (a.e i).source) {B : ℝ} (hB : 0 ≤ B) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ f, a.Twice f →
      (∫ x, |f x| ^ (4:ℕ) ∂b.probability ν) ≤ B →
      (∫ x, b.length f x ^ (4:ℕ) ∂b.probability ν) ≤ B →
      Morrey.FirstBound ν D 4 A (f ∘ a.e i) := by
  obtain ⟨L,hL,bd⟩ := b.chart_firstBound_factor ν i hd sub (by norm_num : (0:ℝ) ≤ 4)
  refine ⟨L*B,mul_nonneg hL hB,fun f hf val grad => bd f hf ?_ ?_⟩
  · simpa only [Real.rpow_ofNat] using val
  · simpa only [Real.rpow_ofNat] using grad

end Kahler.ComplexCover.Potential
