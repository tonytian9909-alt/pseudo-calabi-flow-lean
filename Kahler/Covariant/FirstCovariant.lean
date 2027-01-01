module

public import Kahler.Covariant.PointwiseCovariant
public import Kahler.RealDifferential
import Kahler.FrameNormInvariant
import Kahler.FrameOperatorBound

/-! # The first covariant norm of a scalar

For a covector the Hilbert–Schmidt norm is the sharp dual norm of the
metric. Applied to the scalar differential this identifies the order-one
term with the intrinsic differential, including the real metric factor.
-/

@[expose] public section
namespace Kahler
open Module

namespace Covariant
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The first derivative has no connection terms because the initial
tensor has no slots. -/
theorem normInFrame_scalar_one (B : E → E →L[ℝ] E →L[ℝ] ℝ)
    {f : E → ℝ} {x : E} (hd : DifferentiableAt ℝ f x) (e : Fin (finrank ℝ E) → E) :
    normInFrame B (scalarTensor E ∘ f) 1 x e =
      Real.sqrt (∑ i, (fderiv ℝ f x (e i)) ^ 2) := by
  have eq := ((scalarTensor E).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  unfold normInFrame frameNorm
  apply congrArg Real.sqrt
  rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin (finrank ℝ E))).symm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iterated_succ, iterated_zero, derivative_apply, eq]
  simp

variable [FiniteDimensional ℝ E]

/-- The dual vector realizes the square sum, also when the covector
vanishes or the underlying space has dimension zero. -/
theorem IsFrame.sqrt_sum_sq_le_iff {B : E →L[ℝ] E →L[ℝ] ℝ}
    {e : Fin (finrank ℝ E) → E} (he : IsFrame B e)
    (L : E →L[ℝ] ℝ) {C : ℝ} (hc : 0 ≤ C) :
    Real.sqrt (∑ i, (L (e i)) ^ 2) ≤ C ↔ ∀ v, |L v| ≤ C * Real.sqrt (B v v) := by
  constructor
  · intro bound v
    have repr := congrArg L (he.basis.sum_repr v)
    simp only [map_sum, map_smul, smul_eq_mul, he.basis_apply] at repr
    have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i => he.basis.repr v i) (fun i => L (e i))
    rw [repr, he.sum_sq_repr] at cs
    have pos : 0 ≤ B v v := by
      rw [← he.sum_sq_repr]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [← Real.sqrt_sq_eq_abs, mul_comm]
    refine (Real.sqrt_le_sqrt cs).trans ?_
    rw [Real.sqrt_mul pos]
    exact mul_le_mul_of_nonneg_left bound (Real.sqrt_nonneg _)
  · intro bound
    let w := ∑ i, L (e i) • e i
    have eval : L w = ∑ i, (L (e i)) ^ 2 := by simp [w, map_sum, sq]
    have dual : B w w = L w := DFunLike.congr_fun (he.dual L) w
    have pos : 0 ≤ L w := eval.symm ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _
    have test := bound w
    rw [dual, abs_of_nonneg pos] at test
    rw [← eval]
    rcases (Real.sqrt_nonneg (L w)).eq_or_lt with hz | hp
    · exact hz.symm.trans_le hc
    apply le_of_mul_le_mul_right _ hp
    rwa [← sq, Real.sq_sqrt pos]

end Covariant

namespace ComplexCover.Potential
open Kahler.Covariant

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X]
  {a : ComplexCover ι κ X} {b : a.Potential} {φ : X → ℝ}

theorem scalarJetNorm_one (hb : b.Smooth) (sf : a.SmoothScalar φ) (x : X) :
    b.scalarJetNorm φ 1 x = b.differentialNorm φ x := by
  have hy := a.point_mem x
  obtain ⟨e, he⟩ := b.exists_frame hy
  have hd := ((sf _).contDiffAt ((a.e _).open_source.mem_nhds hy)).differentiableAt (by simp)
  have chart := scalarJetNorm_chart hb sf hy he 1
  rw [a.point_eq] at chart
  rw [chart, scalarField, normInFrame_scalar_one _ hd,
    b.differentialNorm_eq_of_charts (by simp) sf]
  have sharp {C : ℝ} (hc : 0 ≤ C) :
      Real.sqrt (∑ i, (fderiv ℝ (φ ∘ a.e (a.index x)) (a.point x) (e i)) ^ 2) ≤ C ↔
        Real.sqrt 2 * b.length φ x ≤ C :=
    (he.sqrt_sum_sq_le_iff _ hc).trans (b.speed_bound_iff_at hy hd hc)
  exact le_antisymm
    ((sharp (mul_nonneg (Real.sqrt_nonneg _) (b.length_nonneg φ x))).mpr le_rfl)
    ((sharp (Real.sqrt_nonneg _)).mp le_rfl)

end ComplexCover.Potential
end Kahler
