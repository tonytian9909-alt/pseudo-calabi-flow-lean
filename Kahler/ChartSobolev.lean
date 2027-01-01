module

public import Kahler.Covariant.CovariantSobolev
public import Kahler.AtlasSobolev
import Kahler.ReverseFrame
import Kahler.GradientChartIntegral
import Mathlib.Tactic.Choose

/-! # Localizing intrinsic Sobolev estimates in a finite atlas

All constants precede the scalar field and its norm. A lower bound on
the chart density is needed only on the compact subdomain of interest.
-/
@[expose] public section
namespace Kahler.ComplexCover
open Kahler.Covariant MeasureTheory Set
open scoped ContDiff

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X]
  {a : ComplexCover ι κ X} {b : a.Potential} {φ : X → ℝ}
  {i : κ} {D : Set (ι → ℂ)} {q : ℝ}

namespace Potential

/-- One constant for all derivative orders and all positive moment exponents. -/
theorem Smooth.coordinate_power (hb : b.Smooth)
    (hd : IsCompact D) (sub : D ⊆ (a.e i).source) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℝ, 0 < q → ∀ φ, a.SmoothScalar φ → ∀ y ∈ D, ∀ j ≤ k,
      ‖iteratedFDeriv ℝ j (φ ∘ a.e i) y‖ ^ q ≤ C ^ q * b.jetDensity k q φ (a.e i y) := by
  have reg : ContDiffOn ℝ ∞ (b.realChart i) (a.e i).source :=
    fun _ hy => (hb.realChart_at hy).contDiffWithinAt
  obtain ⟨C,hc,est⟩ := scalar_bound_of_frame (a.e i).open_source reg
    (fun _ hy => (b.realChart_metric hy).2) hd sub k
  refine ⟨C,hc,fun q hq φ sf y hy j hj => ?_⟩
  obtain ⟨e,he⟩ := b.exists_frame (sub hy)
  have nn := b.jetDensity_nonneg k q φ (a.e i y)
  have cap := est _ (sf i) y hy e he _ (Real.rpow_nonneg nn q⁻¹) (fun l hl =>
    (scalarJetNorm_chart hb sf (sub hy) he l).symm.trans_le
      (b.scalarJetNorm_le_density φ _ hq hl)) j hj
  apply (Real.rpow_le_rpow (norm_nonneg _) cap hq.le).trans
  rw [Real.mul_rpow hc (Real.rpow_nonneg nn _), Real.rpow_inv_rpow nn hq.ne']

variable [Fintype κ] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
  (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

/-- The factor accounts for the chosen Haar unit, the real volume,
and all lower covariant derivatives in the coordinate derivative. -/
theorem Smooth.chart_moment (hb : b.Smooth)
    (hd : IsCompact D) (sub : D ⊆ (a.e i).source) (k : ℕ) (hq : 0 < q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ φ, a.SmoothScalar φ → ∀ j ≤ k,
      (∫ y in D, ‖iteratedFDeriv ℝ j (φ ∘ a.e i) y‖ ^ q ∂ν) ≤
        C * b.covariantSobolev k q φ ^ q := by
  obtain ⟨δ,hδ,lower⟩ := hd.exists_forall_le' ((b.continuous_density i).mono sub)
    (fun y hy => b.density_pos i y (sub hy))
  obtain ⟨A,ha,cap⟩ := hb.coordinate_power hd sub k
  let B := A ^ q / δ * (b.volume ν).real univ
  have nn : 0 ≤ B := mul_nonneg (div_nonneg (Real.rpow_nonneg ha _) hδ.le) measureReal_nonneg
  let V := b.riemannianVolume.real univ
  have pos : 0 ≤ V := measureReal_nonneg
  refine ⟨B / V * ((k+1 : ℕ) : ℝ), mul_nonneg (div_nonneg nn pos) (Nat.cast_nonneg _),?_⟩
  intro φ sf j hj
  have cmp := b.chart_integral_le ν hd.measurableSet sub (Real.rpow_nonneg ha q) hδ lower
    (continuous_jetDensity hb sf k hq.le) (b.jetDensity_nonneg k q φ)
    (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) (fun y hy => cap q hq φ sf y hy j hj)
  rw [b.probability_eq_riemannian ν, b.integral_riemannianProbability] at cmp
  apply cmp.trans
  rw [mul_div_assoc', ← div_mul_eq_mul_div, mul_assoc (B / V)]
  exact mul_le_mul_of_nonneg_left (integral_jetDensity_le hb sf hq
    (b.covariantSobolev_nonneg _ _ _) le_rfl) (div_nonneg nn pos)

end Potential

/-- Root the moment exactly once after summing the chart and derivative
indices. The constant is independent of the choice of potential. -/
theorem Shrink.jetMoment_le_covariant [Fintype κ] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] (r : a.Shrink) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
    (hb : b.Smooth) (k : ℕ) (hq : 0 < q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ φ, a.SmoothScalar φ →
      (r.jetMoment ν k q φ) ^ q⁻¹ ≤ C * b.covariantSobolev k q φ := by
  choose A nn cap using fun i => hb.chart_moment ν
    (r.compact_source i).1 (r.compact_source i).2 k hq
  let S := ∑ i, ∑ _j ∈ Finset.range (k+1), A i
  have pos : 0 ≤ S := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => nn _
  refine ⟨S ^ q⁻¹, Real.rpow_nonneg pos _, fun φ sf => ?_⟩
  have bound : r.jetMoment ν k q φ ≤ S * b.covariantSobolev k q φ ^ q := by
    unfold S jetMoment
    simp only [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj =>
      cap i φ sf j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  have nonneg : 0 ≤ r.jetMoment ν k q φ := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  have z := b.covariantSobolev_nonneg k q φ
  exact (Real.rpow_le_rpow nonneg bound (inv_nonneg.mpr hq.le)).trans_eq (by
    rw [Real.mul_rpow pos (Real.rpow_nonneg z _), Real.rpow_rpow_inv z hq.ne'])

end Kahler.ComplexCover
