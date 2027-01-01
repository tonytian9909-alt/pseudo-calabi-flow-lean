module

public import Kahler.FormGradient
public import Kahler.GradientSquare

/-! # Form bounds relative to the normalized Dirichlet energy

A pointwise Hilbert–Schmidt bound controls the gradient contraction
with the same constant after integration. Both the form estimate and
the scalar estimate use the complex gradient convention.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MeasureTheory

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} (b : a.Potential) {f : M → ℝ}

theorem formGradient_abs_le (T : a.Form) (hf : a.Twice f) (x : M) :
    |b.formGradient T f x| ≤ Real.sqrt (T.contraction T b x) * b.gradEnergy f x := by
  have sq : (Form.gradient hf).contraction (Form.gradient hf) b x =
      b.gradEnergy f x ^ 2 := b.gradient_tensor_sq hf x
  refine (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _)
    (b.gradEnergy_nonneg f x))).mp ?_
  rw [sq_abs, mul_pow, Real.sq_sqrt (T.contraction_nonneg b x), ← sq]
  exact T.contraction_sq_le (Form.gradient hf) b x

variable [Fintype κ] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [Nonempty M]
  (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure] {A B : ℝ}

theorem integral_abs_le_dirichlet (hf : a.Twice f) {g : M → ℝ} (hg : Continuous g)
    (h : ∀ x, |g x| ≤ A * b.gradEnergy f x) :
    |∫ x, g x ∂b.probability ν| ≤ A * b.dirichlet ν f := by
  rw [dirichlet, ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono ?_ ?_ h)
  · exact hg.abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · exact ((b.continuous_gradEnergy hf).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).const_mul A

theorem integral_formGradient_abs_le (T : a.Form) (hf : a.Twice f)
    (hA : ∀ x, Real.sqrt (T.contraction T b x) ≤ A) :
    |∫ x, b.formGradient T f x ∂b.probability ν| ≤ A * b.dirichlet ν f :=
  b.integral_abs_le_dirichlet ν hf (b.continuous_formGradient T hf) fun x =>
    (b.formGradient_abs_le T hf x).trans
      (mul_le_mul_of_nonneg_right (hA x) (b.gradEnergy_nonneg f x))

theorem integral_mul_gradEnergy_abs_le (hf : a.Twice f) {q : M → ℝ} (hq : Continuous q)
    (hB : ∀ x, |q x| ≤ B) :
    |∫ x, q x * b.gradEnergy f x ∂b.probability ν| ≤ B * b.dirichlet ν f := by
  apply b.integral_abs_le_dirichlet ν hf (hq.mul (b.continuous_gradEnergy hf))
  intro x
  rw [Pi.mul_apply, abs_mul, abs_of_nonneg (b.gradEnergy_nonneg f x)]
  exact mul_le_mul_of_nonneg_right (hB x) (b.gradEnergy_nonneg f x)

end Kahler.ComplexCover.Potential
