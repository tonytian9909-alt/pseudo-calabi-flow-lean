module

public import Kahler.RealMetricForm
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Analysis.Real.Sqrt

/-! # Orthonormal frames for variable real metrics

The ambient norm is left unchanged. Orthonormality is expressed by the
Gram matrix of a specified form, so the same vector space can carry
different metrics at different points.
-/

@[expose] public section
noncomputable section
namespace Kahler.Covariant
open Module MatrixCalculus
open scoped ComplexOrder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A real frame with identity Gram matrix for the specified form. -/
def IsFrame (B : E →L[ℝ] E →L[ℝ] ℝ) (e : Fin (finrank ℝ E) → E) : Prop :=
  ∀ i j, B (e i) (e j) = if i = j then 1 else 0

namespace IsFrame
variable {B : E →L[ℝ] E →L[ℝ] ℝ} {e : Fin (finrank ℝ E) → E} (h : IsFrame B e)

include h in
theorem linearIndependent : LinearIndependent ℝ e := by
  apply LinearMap.linearIndependent_of_isOrthoᵢ (B := B.toBilinForm)
  · exact fun i j ne => (h i j).trans (ite_eq_right ne)
  · exact fun i => ne_zero_of_eq_one ((h i i).trans (ite_eq_left rfl))

variable [FiniteDimensional ℝ E]

include h in
theorem span_eq_top : Submodule.span ℝ (Set.range e) = ⊤ :=
  h.linearIndependent.span_eq_top_of_card_eq_finrank' (Fintype.card_fin _)

/-- The frame itself gives a basis, also in real dimension zero. -/
def basis : Basis (Fin (finrank ℝ E)) ℝ E := Basis.mk h.linearIndependent h.span_eq_top.ge

@[simp] theorem basis_apply (i : Fin (finrank ℝ E)) : h.basis i = e i := by
  simp [basis]

theorem repr (x : E) (i : Fin (finrank ℝ E)) : h.basis.repr x i = B (e i) x := by
  have eq := congrArg (B (e i)) (h.basis.sum_repr x)
  simpa [map_sum, h i] using eq

include h in
theorem sum_repr (x : E) : (∑ i, B (e i) x • e i) = x := by
  simpa only [h.repr,basis_apply] using h.basis.sum_repr x

end IsFrame

/-- Diagonalize the symmetric form and normalize the resulting vectors. -/
theorem exists_frame [FiniteDimensional ℝ E] (B : E →L[ℝ] E →L[ℝ] ℝ)
    (symm : ∀ v w, B v w = B w v) (pos : ∀ v, v ≠ 0 → 0 < B v v) :
    ∃ e, IsFrame B e := by
  let := invertibleOfNonzero (two_ne_zero : (2 : ℝ) ≠ 0)
  have s : LinearMap.IsSymm B.toBilinForm := ⟨symm⟩
  obtain ⟨b,hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis s
  refine ⟨fun i => (Real.sqrt (B (b i) (b i)))⁻¹ • b i,fun i j => ?_⟩
  simp only [map_smul,_root_.smul_apply,smul_eq_mul]
  split
  · subst j
    have h := pos _ (b.ne_zero i)
    rw [← mul_assoc,← sq,inv_pow,Real.sq_sqrt h.le,inv_mul_cancel₀ h.ne']
  · next ne =>
      have z : B (b i) (b j) = 0 := hb ne
      rw [z,mul_zero,mul_zero]

/-- The factor two in the real Kähler metric is included in the normalization. -/
theorem exists_frame_realMetricForm {ι : Type*} [Fintype ι] {A : Matrix ι ι ℂ}
    (h : A.PosDef) : ∃ e, IsFrame (realMetricForm A) e :=
  exists_frame _ (realMetricForm_symm h.isHermitian) (realMetricForm_pos h)

end Kahler.Covariant
