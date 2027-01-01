module

public import PCF.Linearization.Weak
public import Mathlib.MeasureTheory.Function.L2Space

/-! # Weak pressure on a compact finite measure space

Pass from continuous tests to L² data. The two scalar operators will
be the complex Laplacian and the contraction of a test Hessian with
a prescribed continuous Hermitian form.
-/
@[expose] public section
noncomputable section
namespace PCF.ParabolicTheory
open MeasureTheory
open scoped RealInnerProductSpace

variable {M Z : Type*} [TopologicalSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [AddCommGroup Z] [Module ℝ Z] (μ : Measure M) [IsFiniteMeasure μ]

theorem test_pair (f : C(M,ℝ)) (v : Lp ℝ 2 μ) :
    ⟪ContinuousMap.toLp 2 μ ℝ f, v⟫ = ∫ x, v x * f x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [f.coeFn_toLp (p := 2) (𝕜 := ℝ) μ] with _ h
  rw [h]
  simp

theorem test_sq (f : C(M,ℝ)) :
    ‖ContinuousMap.toLp 2 μ ℝ f‖^2 = ∫ x, f x^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.ContinuousMap.inner_toLp]
  simp [sq]

/-- The solution operator depends on the test operators, the measure
and the gauge density, and works simultaneously for every L² input. -/
theorem weak_L2 (D A : Z →ₗ[ℝ] C(M,ℝ)) (d : C(M,ℝ))
    {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ z, (∫ x, A z x ^ 2 ∂μ) ≤ C^2 * ∫ x, D z x ^ 2 ∂μ)
    (he : ∀ z, ∫ x, D z x ∂μ = 0) (hm : ∫ x, d x ∂μ = 1) :
    ∃ Q : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ,
      ‖Q‖ ≤ ‖ContinuousMap.toLp 2 μ ℝ d‖ * ‖ContinuousMap.toLp 2 μ ℝ (1 : C(M,ℝ))‖ * C ∧
      (∀ v, ∫ x, Q v x * d x ∂μ = 0) ∧
      ∀ v z, (∫ x, Q v x * D z x ∂μ) = ∫ x, v x * A z x ∂μ := by
  let j : C(M,ℝ) →L[ℝ] Lp ℝ 2 μ := ContinuousMap.toLp 2 μ ℝ
  let m := innerSL ℝ (j d)
  have hn : m (j 1) = 1 := by
    simp [m, j, MeasureTheory.ContinuousMap.inner_toLp, hm]
  have hz (z) : ⟪j (D z), j 1⟫ = 0 := by
    simp [j, MeasureTheory.ContinuousMap.inner_toLp, he]
  have ha (z) : ‖j (A z)‖ ≤ C * ‖j (D z)‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).mp
    rw [mul_pow, test_sq, test_sq]
    exact h z
  obtain ⟨Q,hq,qm,qw,_⟩ := weak_operator (j.toLinearMap.comp D) (j.toLinearMap.comp A)
    hc ha hn hz
  rw [show ‖m‖ = ‖j d‖ from innerSL_apply_norm _ _] at hq
  refine ⟨Q,hq,fun v => ?_, fun v z => ?_⟩
  · rw [← test_pair]
    exact qm v
  · rw [← test_pair, ← test_pair]
    exact qw v z

end PCF.ParabolicTheory
