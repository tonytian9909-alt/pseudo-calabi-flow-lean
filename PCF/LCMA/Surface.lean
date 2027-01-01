module

public import PCF.LCMA.TraceOne

/-! # The fixed background estimate on a Riemann surface

In complex dimension one the density cancels the inverse metric in
the linearized operator. For the spatial estimate in §5.2, Step 3,
we retain the L² norm of v, so no zero-mean condition is needed.
-/
@[expose] public section
namespace PCF.LCMA
open Kahler MeasureTheory

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι]

section Cancellation

variable [TopologicalSpace X] {a : ComplexCover ι κ X}

/-- The same cancellation as in the trace source applies to the
Hessian of every twice differentiable scalar. -/
theorem TraceOne.laplacian (b u : a.Potential) (one : Fintype.card ι = 1)
    {v : X → ℝ} (hv : a.Twice v) (x : X) :
    Real.exp (b.ratio u x) * u.laplacian v x = b.laplacian v x := by
  obtain ⟨inst⟩ := Fintype.card_eq_one_iff_nonempty_unique.mp one
  have e := TraceOne.source_eq_one b u one x
  rw [Wedge.trace, Fintype.sum_unique] at e
  rw [← b.frame_lap u hv, ← b.frame_normalLap u hv, NormalPair.lap, NormalPair.normalLap,
    ScalarHessian.lap, ScalarHessian.lap, Fintype.sum_unique, Fintype.sum_unique,
    ← mul_assoc, e]

end Cancellation

variable [MetricSpace X] [MeasurableSpace X] {a : ComplexCover ι κ X}

/-- The two fixed background estimates. The functional W stands for
the W²,² norm on the common class of chartwise C² tests. The first
constant is elliptic and the second is for Sobolev embedding. -/
def SurfaceAnalysis (b : a.Potential) (μ : Measure X) : Prop :=
  ∃ (W : (X → ℝ) → ℝ) (E S : ℝ), 0 < E ∧ 0 < S ∧
    (∀ v, a.Twice v → W v ≤ E * (Real.sqrt (∫ x, (v x)^2 ∂μ) +
      Real.sqrt (∫ x, (b.laplacian v x)^2 ∂μ))) ∧
    (∀ v, a.Twice v → HolderBound (1/2) (S * W v) v)

variable {μ : Measure X} [IsProbabilityMeasure μ] [CompactSpace X] [BorelSpace X]

private theorem sqrt_integral_sq_le {f : X → ℝ} (hf : Continuous f) {M : ℝ} (hm : 0 ≤ M)
    (bound : ∀ x, |f x| ≤ M) : Real.sqrt (∫ x, (f x)^2 ∂μ) ≤ M := by
  refine Real.sqrt_le_iff.mpr ⟨hm, ?_⟩
  calc
    _ ≤ ∫ _ : X, M^2 ∂μ := by
      apply integral_mono ((hf.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) (integrable_const _)
      intro x
      exact sq_le_sq.mpr ((bound x).trans (le_abs_self _))
    _ = _ := by simp

theorem SurfaceAnalysis.holder {b : a.Potential} (s : SurfaceAnalysis b μ)
    (one : Fintype.card ι = 1) :
    ∃ J : ℝ, 0 < J ∧ ∀ u : a.Potential, ∀ v : X → ℝ, a.Twice v →
      ∀ M K : ℝ, 0 ≤ M → 0 ≤ K → (∀ x, |v x| ≤ M) →
      (∀ x, |Real.exp (b.ratio u x) * u.laplacian v x| ≤ K) →
      HolderBound (1/2) (J * (M + K)) v := by
  obtain ⟨W, E, S, hE, hS, elliptic, embed⟩ := s
  refine ⟨S * E, mul_pos hS hE, ?_⟩
  intro u v hv M K hM hK mv mk x y
  simp_rw [TraceOne.laplacian b u one hv] at mk
  refine (embed v hv x y).trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg dist_nonneg _))
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hS.le
  exact (elliptic v hv).trans (mul_le_mul_of_nonneg_left (add_le_add
    (sqrt_integral_sq_le (a.continuous_test hv) hM mv)
    (sqrt_integral_sq_le (b.continuous_laplacian hv) hK mk)) hE.le)

end PCF.LCMA
