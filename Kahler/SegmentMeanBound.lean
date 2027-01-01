module

public import Kahler.Energy.CoverAubinFirstVariation
public import Kahler.MixedTraceBound
import Mathlib.Tactic.Abel

/-! # Uniform energy difference quotients on ordered segments

The determinant along the segment dominates the contribution from
the initial metric. Thus the two supporting inequalities for energy
give a first variation estimate independent of derivatives of either
endpoint. The bound is uniform under decreasing approximation.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open MeasureTheory Set

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X]
  {a : ComplexCover ι κ X} {b u v : a.Potential} {t : ℝ}
local notation "n" => Fintype.card ι

/-- A pointwise determinant bound. The two metrics can lie in different classes. -/
theorem exp_ratio_segment_ge_pow (u v : a.Potential) (ht : t ∈ Icc 0 1) (x : X) :
    (1 - t)^n ≤ Real.exp (u.ratio (u.segment v t) x) := by
  rw [u.exp_ratio_segment_prod v ht x, ← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => sub_nonneg.mpr ht.2)
    (fun i _ => le_add_of_nonneg_right (mul_nonneg ht.1 ((u.frame v x).pos i).le))

variable [Fintype κ] [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
  {φ ψ : X → ℝ}

include w

/-- Within one class the common total mass cancels in the probability measures. -/
theorem Represents.segment_integral_lower (h : u.Represents v φ) (ht : t ∈ Icc 0 1)
    {f : X → ℝ} (hf : Continuous f) (pos : ∀ x, 0 ≤ f x) :
    (1 - t)^n * (∫ x, f x ∂u.probability ν) ≤
      ∫ x, f x ∂(u.segment v t).probability ν := by
  rw [(h.segment ht).probability_ratio w ν, integral_exp_density (u.continuous_ratio _),
    ← integral_const_mul]
  exact integral_mono ((continuous_const.mul hf).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))
    (((u.continuous_ratio _).rexp.mul hf).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    (fun x => mul_le_mul_of_nonneg_right (u.exp_ratio_segment_ge_pow v ht x) (pos x))

/-- The secant slope lies between the initial mean and that mean
multiplied by the fraction of volume retained along the segment. -/
theorem Represents.aubinMabuchi_segment_slope (h : b.Represents u φ) (k : b.Represents v ψ)
    (ht : t ∈ Ioo 0 1) (lo : ∀ x, 0 ≤ ψ x - φ x) :
    (b.aubinMabuchi ν (u.segment v t) ((1-t) • φ + t • ψ) - b.aubinMabuchi ν u φ) / t ∈
      Icc ((1-t)^n * ∫ x, (ψ x - φ x) ∂u.probability ν)
        (∫ x, (ψ x - φ x) ∂u.probability ν) := by
  have cl := Ioo_subset_Icc_self ht
  have bounds := h.aubinMabuchi_bounds w ν (h.between k cl)
  have shift : (1-t) • φ + t • ψ - φ = t • (ψ - φ) := by
    rw [sub_smul, one_smul, smul_sub]
    abel
  rw [shift] at bounds
  simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul] at bounds
  have lower := (h.diff k).segment_integral_lower w ν cl
    (a.continuous_test (h.diff k).twice) lo
  constructor
  · rw [le_div_iff₀ ht.1, mul_comm _ t]
    exact (mul_le_mul_of_nonneg_left lower ht.1.le).trans bounds.1
  · rw [div_le_iff₀ ht.1, mul_comm _ t]
    exact bounds.2

/-- Uniform error for the first variation. The constant M bounds
the increment alone, without an ellipticity or density bound. -/
theorem Represents.aubinMabuchi_segment_bound (h : b.Represents u φ) (k : b.Represents v ψ)
    {t M : ℝ} (ht : t ∈ Ioo 0 1) (lo : ∀ x, 0 ≤ ψ x - φ x)
    (hi : ∀ x, ψ x - φ x ≤ M) :
    |(b.aubinMabuchi ν (u.segment v t) ((1-t) • φ + t • ψ) - b.aubinMabuchi ν u φ) / t -
      (∫ x, (ψ x - φ x) ∂u.probability ν)| ≤ (1 - (1-t)^n) * M := by
  obtain ⟨lower, upper⟩ := h.aubinMabuchi_segment_slope w ν k ht lo
  have cap : (∫ x, (ψ x - φ x) ∂u.probability ν) ≤ M := by
    have int := (a.continuous_test (h.diff k).twice).integrable_of_hasCompactSupport
      (μ := u.probability ν) (HasCompactSupport.of_compactSpace _)
    simpa only [integral_const, probReal_univ, one_smul, Pi.sub_apply] using
      integral_mono int (integrable_const M) hi
  have nn : 0 ≤ 1 - (1-t)^n :=
    sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr ht.2.le) (sub_le_self _ ht.1.le))
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr upper)]
  refine (sub_le_sub_left lower _).trans ?_
  rw [← one_sub_mul]
  exact mul_le_mul_of_nonneg_left cap nn

end Kahler.ComplexCover.Potential
