module

public import Kahler.TracePencil
public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Set.Infinite

/-! # The top horizontal coefficient of a determinant pencil

A matrix pulled back under the projection dropping coordinate zero
contributes no vertical differential. The term with all horizontal
factors therefore sees only the vertical diagonal entry of the other
matrix. The polynomial parameter counts the horizontal factors.
-/
@[expose] public section
noncomputable section
namespace Kahler.MatrixCalculus
open Polynomial Matrix
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- If a row of the slope vanishes, reverse the pencil in degree one
less than the dimension. The constant term of the reversed pencil
has that row supplied by the base matrix. -/
theorem det_pencil_zero_row (G A : Matrix ι ι ℂ) (i : ι) (h : ∀ j, A i j = 0) :
    ∃ q : ℝ[X], q.natDegree ≤ Fintype.card ι - 1 ∧
      (∀ t : ℝ, (G + t • A).det.re = q.eval t) ∧
      q.coeff (Fintype.card ι - 1) = (A.updateRow i (G i)).det.re := by
  obtain ⟨q,hq,eq⟩ := det_pencil_poly_of_det_eq_zero G A (det_eq_zero_of_row_eq_zero i h)
  refine ⟨q,hq,eq,?_⟩
  let B := A.updateRow i (G i)
  let D := G.updateRow i 0
  obtain ⟨p,_,ep⟩ := det_pencil_poly B D
  have rev : reflect (Fintype.card ι - 1) q = p := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.Ioi_infinite (0:ℝ)).mono ?_
    intro t ht
    have pos : 0 < t := ht
    let := invertibleOfNonzero (inv_pos.mpr pos).ne'
    have e := eval₂_reflect_mul_pow (RingHom.id ℝ) t⁻¹ _ q hq
    rw [eval₂_id, eval₂_id, invOf_eq_inv, inv_inv, ← eq, inv_pow, ← div_eq_mul_inv] at e
    have scale :
        B + t • D = ((t : ℂ) • (G + t⁻¹ • A)).updateRow i (G i) := by
      ext j k
      by_cases hj : j = i
      · simp [hj,B,D]
      · simp [B,D,hj,Complex.real_smul,
          mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr pos.ne'),add_comm]
    have row : (G + t⁻¹ • A).updateRow i (G i) = G + t⁻¹ • A := by
      ext j k
      by_cases hj : j = i <;> simp [hj,h]
    exact ((div_eq_iff (pow_ne_zero _ pos.ne')).mp e).trans (by
      rw [← ep,scale,det_updateRow_smul_left,row,← Complex.ofReal_pow,
        Complex.re_ofReal_mul,mul_comm])
  have top := congrArg (fun f : ℝ[X] => f.coeff 0) rev
  rw [coeff_reflect,revAt_zero,coeff_zero_eq_eval_zero,← ep,zero_smul,add_zero] at top
  exact top

variable {m : ℕ}

/-- Matrix of the pullback from the last m complex coordinates. -/
def fiberLift (H : Matrix (Fin m) (Fin m) ℂ) : Matrix (Fin (m+1)) (Fin (m+1)) ℂ :=
  Matrix.of (Fin.cons 0 fun i => Fin.cons 0 (H i))

@[simp] theorem fiberLift_zero_left (H : Matrix (Fin m) (Fin m) ℂ) (j : Fin (m+1)) :
    fiberLift H 0 j = 0 := rfl

@[simp] theorem fiberLift_zero_right (H : Matrix (Fin m) (Fin m) ℂ) (i : Fin (m+1)) :
    fiberLift H i 0 = 0 := by
  cases i using Fin.cases <;> rfl

@[simp] theorem fiberLift_succ_succ (H : Matrix (Fin m) (Fin m) ℂ) (i j : Fin m) :
    fiberLift H i.succ j.succ = H i j := rfl

/-- The extra complex line is in the kernel. -/
theorem fiberLift_posSemidef_iff {H : Matrix (Fin m) (Fin m) ℂ} :
    (fiberLift H).PosSemidef ↔ H.PosSemidef := by
  constructor
  · exact fun h => h.submatrix Fin.succ
  intro h
  refine posSemidef_iff_dotProduct_mulVec_of_complex.mpr fun v => ?_
  simpa [dotProduct, mulVec, Fin.sum_univ_succ] using h.dotProduct_mulVec_nonneg (v ∘ Fin.succ)

/-- The horizontal coefficient does not require either matrix to be
invertible. In particular it vanishes when the horizontal form degenerates. -/
theorem det_fiber_pencil_poly (G : Matrix (Fin (m+1)) (Fin (m+1)) ℂ)
    (H : Matrix (Fin m) (Fin m) ℂ) :
    ∃ q : ℝ[X], q.natDegree ≤ m ∧ (∀ t : ℝ, (G + t • fiberLift H).det.re = q.eval t) ∧
      q.coeff m = (G 0 0 * H.det).re := by
  obtain ⟨q,hq,eq,top⟩ := det_pencil_zero_row G (fiberLift H) 0 (fiberLift_zero_left H)
  rw [Fintype.card_fin,Nat.add_sub_cancel] at hq top
  refine ⟨q,hq,eq,top.trans (congrArg Complex.re ?_)⟩
  have minor : ((fiberLift H).updateRow 0 (G 0)).submatrix
      (0 : Fin (m+1)).succAbove Fin.succ = H := by
    ext i j
    simp
  rw [det_succ_column_zero,Fin.sum_univ_succ,minor]
  simp

/-- A real polynomial determined on the positive ray has the same top
coefficient. This applies also after a choice of interpolation nodes. -/
theorem det_fiber_pencil_coeff (G : Matrix (Fin (m+1)) (Fin (m+1)) ℂ)
    {H : Matrix (Fin m) (Fin m) ℂ} (h : H.PosSemidef) {p : ℝ[X]}
    (e : ∀ t : ℝ, 0 < t → p.eval t = (G + t • fiberLift H).det.re) :
    p.coeff m = (G 0 0).re * H.det.re := by
  obtain ⟨q,_,eq,top⟩ := det_fiber_pencil_poly G H
  have f : p = q := Polynomial.eq_of_infinite_eval_eq p q
    ((Set.Ioi_infinite (0:ℝ)).mono fun t ht => (e t ht).trans (eq t))
  rw [f, top, Complex.mul_re, ← (Complex.nonneg_iff.mp h.det_nonneg).2, mul_zero, sub_zero]

end Kahler.MatrixCalculus
