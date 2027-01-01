module

public import Kahler.CoverMomentGreen

/-! # Green's identity with a real exponential weight

The parameter is unrestricted in the identity. Its sign enters only
when dropping the weighted Dirichlet integral. The density ratio
transfers both sides to a single background probability measure.
-/
@[expose] public section
namespace Kahler
open MeasureTheory
open scoped ENNReal

namespace Green

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
  {μ : Measure X} {G L q : X → ℝ}

/-- Constant changes of the volume unit preserve Green's formula. -/
theorem smul_measure (h : Green μ G L q) (c : ℝ≥0∞) : Green (c • μ) G L q := by
  intro f df d cd
  rw [integral_smul_measure, integral_smul_measure, h f df d cd, smul_neg]

/-- The flux need not be a gradient. The contraction q may have either sign. -/
theorem exp (h : Green μ G L q) (hG : Continuous G) (r : ℝ) :
    (∫ x, Real.exp (r * G x) * L x ∂μ) = -r * ∫ x, Real.exp (r * G x) * q x ∂μ := by
  have d (t : ℝ) : HasDerivAt (fun y => Real.exp (r * y)) (r * Real.exp (r * t)) t := by
    simpa only [mul_one, mul_comm r (Real.exp _)] using ((hasDerivAt_id' t).const_mul r).exp
  have eq := h _ (fun y => r * Real.exp (r * y)) (fun x => d (G x))
    (continuous_const.mul (continuous_const.mul hG).rexp)
  simpa only [mul_assoc, integral_const_mul, neg_mul] using eq

end Green

namespace ComplexCover.Potential

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M] [Fintype κ]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  {a : ComplexCover ι κ M} (u : a.Potential) (w : a.Partition)
  (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure] {G : M → ℝ}
  (hG : ∀ i, ContDiffOn ℝ 2 (G ∘ a.e i) (a.e i).source)

include w hG

/-- The complex gradient uses the same normalization as the moving Laplacian. -/
theorem exp_green (r : ℝ) :
    (∫ x, Real.exp (r * G x) * u.laplacian G x ∂u.probability ν) =
      -r * ∫ x, Real.exp (r * G x) * u.gradEnergy G x ∂u.probability ν :=
  ((u.green_laplacian w ν hG hG).smul_measure _).exp (a.continuous_test hG) r

theorem exp_green_nonpos {r : ℝ} (hr : 0 ≤ r) :
    (∫ x, Real.exp (r * G x) * u.laplacian G x ∂u.probability ν) ≤ 0 := by
  rw [u.exp_green w ν hG r]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr)
    (integral_nonneg fun x => mul_nonneg (Real.exp_pos _).le (u.gradEnergy_nonneg G x))

namespace Represents

variable {b u : a.Potential} {φ : M → ℝ} (h : b.Represents u φ)
include h

/-- A potential difference identifies the two probability measures.
The observable G remains arbitrary. -/
theorem exp_green_background (r : ℝ) :
    (∫ x, Real.exp (b.ratio u x + r * G x) * u.laplacian G x ∂b.probability ν) =
      -r * ∫ x, Real.exp (b.ratio u x + r * G x) * u.gradEnergy G x ∂b.probability ν := by
  simpa only [h.probability_ratio w ν, integral_exp_density (b.continuous_ratio u),
    Real.exp_add, mul_assoc] using u.exp_green w ν hG r

theorem exp_green_background_nonpos {r : ℝ} (hr : 0 ≤ r) :
    (∫ x, Real.exp (b.ratio u x + r * G x) * u.laplacian G x ∂b.probability ν) ≤ 0 := by
  simpa only [h.probability_ratio w ν, integral_exp_density (b.continuous_ratio u),
    Real.exp_add, mul_assoc] using u.exp_green_nonpos w ν hG hr

omit hG in
/-- The logarithmic density minus an arbitrary multiple of the potential.
The coefficients c and r can be chosen independently. -/
theorem tilted_green (c r : ℝ) :
    let z := fun x => b.ratio u x - c * φ x
    (∫ x, Real.exp (b.ratio u x + r * z x) *
      (u.laplacian (b.ratio u) x - c * u.laplacian φ x) ∂b.probability ν) =
      -r * ∫ x, Real.exp (b.ratio u x + r * z x) * u.gradEnergy z x ∂b.probability ν := by
  intro z
  have hp (i) := (h.smooth i).of_le (show (2 : WithTop ℕ∞) ≤ 4 by norm_num)
  have hz (i) : ContDiffOn ℝ 2 (z ∘ a.e i) (a.e i).source :=
    (b.smooth_ratio u i).sub (contDiffOn_const.mul (hp i))
  simpa only [z, laplacian_sub_mul u c (b.smooth_ratio u) hp] using
    h.exp_green_background w ν hz r

omit hG in
theorem tilted_green_nonpos (c : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    let z := fun x => b.ratio u x - c * φ x
    (∫ x, Real.exp (b.ratio u x + r * z x) *
      (u.laplacian (b.ratio u) x - c * u.laplacian φ x) ∂b.probability ν) ≤ 0 := by
  exact (h.tilted_green w ν c r).trans_le
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr)
      (integral_nonneg fun x => mul_nonneg (Real.exp_pos _).le (u.gradEnergy_nonneg _ x)))

end Represents
end ComplexCover.Potential
end Kahler
