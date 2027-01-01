module

public import Kahler.SegmentMixed
public import Kahler.CoverMomentEnergy
public import Kahler.VolumeUnits

/-! # The mixed-volume formula for the Aubin–Mabuchi energy

All terms use the same reference mass. In particular the expression is
independent of choosing unit volume before forming the energy. The segment
integral is evaluated for arbitrary continuous tests in a fixed class.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open MeasureTheory Set

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [Fintype κ]
  {a : ComplexCover ι κ M} (b u : a.Potential)
  (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

local notation "n" => Fintype.card ι

/-- Test the mixed product with k factors from u, removing the multiplicity
from the determinant coefficient and dividing by the reference volume. -/
def mixedMean (k : ℕ) (f : C(M,ℝ)) : ℝ :=
  (b.referenceMass ν)⁻¹ * (b.mixedPower u ν k f / (Nat.choose n k : ℝ))

theorem mixedMean_zero (f : C(M,ℝ)) :
    b.mixedMean u ν 0 f = ∫ x, f x ∂b.probability ν := by
  rw [mixedMean, mixedPower_zero, Nat.choose_zero_right, Nat.cast_one, div_one,
    referenceMass, measureReal_def, probability, integral_smul_measure, ENNReal.toReal_inv,
    smul_eq_mul]

variable {b u} {φ : M → ℝ} (w : a.Partition)

namespace Represents

include w

theorem mixedMean_top (p : b.Represents u φ) (f : C(M,ℝ)) :
    b.mixedMean u ν n f = ∫ x, f x ∂u.probability ν := by
  rw [mixedMean, mixedPower_top, Nat.choose_self, Nat.cast_one, div_one, referenceMass,
    p.mass_real w ν, measureReal_def, probability, integral_smul_measure, ENNReal.toReal_inv,
    smul_eq_mul]

theorem mixedMean_const [Nonempty M] (p : b.Represents u φ) (c : ℝ) {k : ℕ} (hk : k ≤ n) :
    b.mixedMean u ν k (ContinuousMap.const M c) = c := by
  rw [mixedMean, p.mixedPower_const ν w,
    mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'),
    ← referenceMass, ← mul_assoc, inv_mul_cancel₀ (b.referenceMass_pos ν).ne', one_mul]

/-- The reciprocal binomial from the parameter integral is essential
even in complex dimension two. -/
theorem segmentMean_integral (p : b.Represents u φ) (f : C(M,ℝ)) :
    (∫ t in (0:ℝ)..1, b.segmentMean ν u f t) =
      ((n:ℝ)+1)⁻¹ * ∑ k ∈ Finset.range (n+1), b.mixedMean u ν k f := by
  calc
    _ = ∫ t in (0:ℝ)..1, (b.referenceMass ν)⁻¹ *
          ((1-t)^n * (b.testedPolynomial u ν f).eval (t/(1-t))) := by
      apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
      intro t ht
      rw [segmentMean, probability, integral_smul_measure,
        ← (p.segment (Ioo_subset_Icc_self ht)).mass w ν, ENNReal.toReal_inv, smul_eq_mul,
        b.segment_integral_polynomial u ν f ⟨ht.1.le, ht.2⟩]
      rfl
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,
        integral_homogeneous_eval (b.testedPolynomial_degree u ν f), mul_left_comm,
        Finset.mul_sum]
      rfl

omit w in
/-- The normalized finite sum for the actual potential difference. -/
def mixedEnergy (p : b.Represents u φ) : ℝ :=
  ((n:ℝ)+1)⁻¹ * ∑ k ∈ Finset.range (n+1), b.mixedMean u ν k ⟨φ, a.continuous_test p.twice⟩

theorem aubinMabuchi_eq_mixedEnergy (p : b.Represents u φ) :
    b.aubinMabuchi ν u φ = p.mixedEnergy ν :=
  p.segmentMean_integral ν w ⟨φ, a.continuous_test p.twice⟩

end Represents
end Kahler.ComplexCover.Potential
