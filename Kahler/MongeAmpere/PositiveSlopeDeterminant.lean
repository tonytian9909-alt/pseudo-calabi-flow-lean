module

public import Kahler.CoverProbability
public import Kahler.LinearizedPotential

/-! # The global log ratio and the complex determinant equation

Both determinants are positive reals. Thus exponentiation loses no
phase information and cancellation is valid at every chart point.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MeasureTheory Set
open scoped ComplexOrder

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} {b v : a.Potential}

theorem det_eq_exp_ratio (b v : a.Potential) {i : κ} {y : ι → ℂ}
    (hy : y ∈ (a.e i).source) :
    (v.metric i y).det = (Real.exp (b.ratio v (a.e i y)) : ℂ) * (b.metric i y).det := by
  apply Complex.ext
  · rw [Complex.re_ofReal_mul,b.exp_ratio_mul v hy]
  · rw [Complex.mul_im, Complex.ofReal_im, zero_mul, add_zero,
      ← (Complex.pos_iff.mp (b.metric_det_pos hy)).2, mul_zero]
    exact (Complex.pos_iff.mp (v.metric_det_pos hy)).2.symm

theorem Represents.ratio_eq_iff_det {ψ R : M → ℝ} (h : b.Represents v ψ) :
    (∀ x, b.ratio v x = R x) ↔ ∀ i y, y ∈ (a.e i).source →
      (b.metric i y + a.hessian ψ i y).det = (Real.exp (R (a.e i y)) : ℂ) * (b.metric i y).det := by
  constructor
  · intro eq i y hy
    rw [hessian, h.gram hy, add_sub_cancel, b.det_eq_exp_ratio v hy, eq]
  · intro eq x
    have hy := a.point_mem x
    have e := eq _ _ hy
    rw [hessian, h.gram hy, add_sub_cancel, b.det_eq_exp_ratio v hy, a.point_eq] at e
    exact Real.exp_injective (Complex.ofReal_injective
      (mul_right_cancel₀ (b.metric_det_pos hy).ne' e))

section Mass
variable [Fintype κ] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  {ψ R : M → ℝ} (rep : b.Represents v ψ)
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
  (eq : ∀ i y, y ∈ (a.e i).source →
    (b.metric i y + a.hessian ψ i y).det = (Real.exp (R (a.e i y)) : ℂ) * (b.metric i y).det)
include rep w eq

/-- The determinant equation preserves total volume in every chart Haar unit.
For Yau's equation the log density R is the full expression kψ + F. -/
theorem Represents.integral_exp_of_det :
    (∫ x, Real.exp (R x) ∂b.volume ν) = (b.volume ν).real univ := by
  rw [← funext (rep.ratio_eq_iff_det.mpr eq), rep.mass_real w ν,
    measureReal_exp_density (b.continuous_ratio v) (b.volume_ratio ν v) .univ, setIntegral_univ]

/-- Unit mass follows after solving. Only this probability formulation
requires a nonempty manifold. -/
theorem Represents.normalized_of_det [Nonempty M] :
    (∫ x, Real.exp (R x) ∂b.probability ν) = 1 := by
  rw [← funext (rep.ratio_eq_iff_det.mpr eq)]
  exact rep.normalized w ν

end Mass

end Kahler.ComplexCover.Potential
