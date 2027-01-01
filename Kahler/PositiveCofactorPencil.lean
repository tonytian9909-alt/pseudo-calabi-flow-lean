module

public import Kahler.TracePencil
public import Kahler.SimultaneousFrame
import Kahler.FrameContinuity
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic.Ring
import Mathlib.Order.Interval.Set.Infinite

/-! # Coefficientwise positivity for the determinant and its first variation

A frame normalizing G and diagonalizing G + Θ works for every
G + tΘ. The slope Θ and the test A can both have a kernel. Multiplying
the inverse trace by the determinant removes one factor at a time.
-/
@[expose] public section
namespace Kahler.MatrixCalculus
open Matrix Polynomial
open scoped ComplexOrder

variable {ι : Type*} [DecidableEq ι]

/-- All coefficients of a finite product of nonnegative linear factors. -/
theorem coeff_prod_linear_nonneg {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i)
    (s : Finset ι) (k : ℕ) :
    0 ≤ (∏ i ∈ s, (1 + C (d i) * X)).coeff k := by
  induction s using Finset.induction_on generalizing k with
  | empty =>
    rw [Finset.prod_empty, coeff_one]
    split <;> simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, add_mul, one_mul, mul_assoc, coeff_add, coeff_C_mul]
    refine add_nonneg (ih k) (mul_nonneg (hd i) ?_)
    cases k with
    | zero => rw [coeff_X_mul_zero]
    | succ k => rw [coeff_X_mul]; exact ih k

variable [Fintype ι] {G Θ A U : Matrix ι ι ℂ} {d : ι → ℝ} {p : ℝ[X]}

/-- A simultaneous frame for a metric and a semipositive form, with
no regularization of the second form. -/
theorem simultaneous_semidefinite_frame (hg : G.PosDef) (ht : Θ.PosSemidef) :
    ∃ (U : Matrix ι ι ℂ) (d : ι → ℝ), IsUnit U.det ∧ (∀ i, 0 ≤ d i) ∧
      U * G * Uᴴ = 1 ∧ U * Θ * Uᴴ = weights d := by
  obtain ⟨U,a,hu,_,unit,diag⟩ := simultaneous_frame hg (hg.add_posSemidef ht)
  have slope : U * Θ * Uᴴ = weights (fun i => a i - 1) := by
    rw [← add_sub_cancel_left G Θ, Matrix.mul_sub, Matrix.sub_mul, diag, unit, weights,
      weights, ← diagonal_one, diagonal_sub]
    simp only [Complex.ofReal_sub, Complex.ofReal_one]
  refine ⟨U,_,hu,fun i => ?_,unit,slope⟩
  have h := ht.mul_mul_conjTranspose_same U
  rw [slope] at h
  simpa only [weights, diagonal_apply_eq, Complex.ofReal_re] using
    (Complex.nonneg_iff.mp (h.diag_nonneg (i := i))).1

theorem pencil_frame (unit : U * G * Uᴴ = 1) (diag : U * Θ * Uᴴ = weights d) (t : ℝ) :
    U * (G + t • Θ) * Uᴴ = weights (fun i => 1 + t * d i) := by
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, unit, diag, weights,
    weights, ← diagonal_one, ← diagonal_smul, diagonal_add]
  simp only [Pi.smul_apply, Complex.real_smul, Complex.ofReal_add,
    Complex.ofReal_one, Complex.ofReal_mul]

theorem det_pencil_frame (unit : U * G * Uᴴ = 1) (diag : U * Θ * Uᴴ = weights d) (t : ℝ) :
    (G + t • Θ).det.re = G.det.re * ∏ i, (1 + t * d i) := by
  have vol : ‖U.det‖^2 * G.det.re = 1 := by
    rw [← Complex.re_ofReal_mul, ← det_congruence, unit, det_one, Complex.one_re]
  have det : ‖U.det‖^2 * (G + t • Θ).det.re = ∏ i, (1 + t * d i) := by
    rw [← Complex.re_ofReal_mul, ← det_congruence, pencil_frame unit diag t, weights,
      det_diagonal, ← Complex.ofReal_prod, Complex.ofReal_re]
  rw [← det, mul_left_comm, ← mul_assoc, vol, one_mul]

omit [DecidableEq ι] [Fintype ι] in
private theorem eval_factors (d : ι → ℝ) (s : Finset ι) (t : ℝ) :
    (∏ i ∈ s, (1 + C (d i) * X)).eval t = ∏ i ∈ s, (1 + t * d i) := by
  simp [eval_prod,mul_comm t]

/-- The determinant has nonnegative coefficients even for a singular slope. -/
theorem det_pencil_coeff_nonneg (hg : G.PosDef) (ht : Θ.PosSemidef)
    (e : ∀ t : ℝ, 0 < t → p.eval t = (G + t • Θ).det.re) (k : ℕ) : 0 ≤ p.coeff k := by
  obtain ⟨U,d,_,hd,unit,diag⟩ := simultaneous_semidefinite_frame hg ht
  have f : p = C G.det.re * ∏ i, (1 + C (d i) * X) := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.Ioi_infinite (0:ℝ)).mono ?_
    intro t h
    rw [Set.mem_ofPred_eq, e t h, det_pencil_frame unit diag, eval_mul, eval_C, eval_factors]
  rw [f, coeff_C_mul]
  exact mul_nonneg (Complex.pos_iff.mp hg.det_pos).1.le (coeff_prod_linear_nonneg hd _ _)

/-- Nonnegative coefficients of the cofactor contraction. The positive
test can vary independently of the forms defining the pencil. -/
theorem det_trace_pencil_coeff_nonneg (hg : G.PosDef) (ht : Θ.PosSemidef)
    (ha : A.PosSemidef)
    (e : ∀ t : ℝ, 0 < t → p.eval t =
      (G + t • Θ).det.re * ((G + t • Θ)⁻¹ * A).trace.re) (k : ℕ) : 0 ≤ p.coeff k := by
  obtain ⟨U,d,hu,hd,unit,diag⟩ := simultaneous_semidefinite_frame hg ht
  let B := U * A * Uᴴ
  have f : p = ∑ i, C (G.det.re * (B i i).re) *
      ∏ j ∈ Finset.univ.erase i, (1 + C (d j) * X) := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.Ioi_infinite (0:ℝ)).mono ?_
    intro t h
    have pos (i : ι) : 0 < 1 + t * d i :=
      add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (le_of_lt h) (hd i))
    rw [Set.mem_ofPred_eq, e t h, det_pencil_frame unit diag, ← relative_trace_change hu
      (pencil_frame unit diag t).symm (rfl : B = U * A * Uᴴ), weights_inv pos,
      Matrix.trace, Complex.re_sum, Finset.mul_sum, eval_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eval_mul, eval_C, eval_factors, diag_apply, weights, diagonal_mul,
      Complex.re_ofReal_mul, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      mul_assoc, mul_mul_mul_comm, mul_inv_cancel₀ (pos i).ne', one_mul,
      mul_comm _ (B i i).re, ← mul_assoc]
  rw [f,finsetSum_coeff]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [coeff_C_mul]
  exact mul_nonneg (mul_nonneg (Complex.pos_iff.mp hg.det_pos).1.le
    (Complex.nonneg_iff.mp ((ha.mul_mul_conjTranspose_same U).diag_nonneg (i := i))).1)
    (coeff_prod_linear_nonneg hd _ _)

/-- Use the same positive ray for the determinant and every signed test.
The determinant itself is polynomial for arbitrary matrices. -/
theorem det_positive_pencil (G Θ : Matrix ι ι ℂ) :
    ∃ p : ℝ[X], p.natDegree ≤ Fintype.card ι ∧
      ∀ t : ℝ, 0 < t → p.eval t = (G + t • Θ).det.re := by
  obtain ⟨p,d,e⟩ := det_pencil_poly G Θ
  exact ⟨p,d,fun t _ => (e t).symm⟩

/-- A common interpolation degree for the density and its variations. -/
theorem det_trace_positive_pencil (hg : G.PosDef) (ht : Θ.PosSemidef) (A : Matrix ι ι ℂ) :
    ∃ r : ℝ[X], r.natDegree ≤ Fintype.card ι ∧
      ∀ t : ℝ, 0 < t → r.eval t =
        (G + t • Θ).det.re * ((G + t • Θ)⁻¹ * A).trace.re := by
  obtain ⟨r,d,e⟩ := det_trace_pencil_poly G Θ A
  exact ⟨r,d.trans (Nat.sub_le _ _),fun t h =>
    (e t (hg.add_posSemidef (ht.smul h.le)).det_pos).symm⟩

variable {r : ℝ[X]}

open scoped Matrix.Norms.Operator Topology in
private theorem det_pencil_derivative (hg : G.PosDef) (ht : Θ.PosSemidef)
    (ep : ∀ t : ℝ, 0 < t → p.eval t = (G + t • Θ).det.re)
    (t : ℝ) (h : 0 < t) :
    p.derivative.eval t = (G + t • Θ).det.re * ((G + t • Θ)⁻¹ * Θ).trace.re := by
  have pos := (hg.add_posSemidef (ht.smul h.le)).det_pos
  have da : HasDerivAt (fun s : ℝ => G + s • Θ) Θ t := by
    simpa only [one_smul] using! ((hasDerivAt_id' t).smul_const Θ).const_add G
  have d := det_hasDerivAt da (isUnit_iff_ne_zero.mpr pos.ne')
  have der : HasDerivAt (fun s : ℝ => (G + s • Θ).det.re)
      ((G + t • Θ).det.re * ((G + t • Θ)⁻¹ * Θ).trace.re) t := by
    simpa only [Function.comp_def, Complex.reCLM_apply, Complex.mul_re,
      (Complex.pos_iff.mp pos).2.symm, zero_mul, sub_zero] using
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt t d
  refine (p.hasDerivAt t).unique (der.congr_of_eventuallyEq ?_)
  filter_upwards [lt_mem_nhds h] with s hs using ep s hs

/-- Varying in the direction Θ inserts one extra horizontal factor. -/
theorem det_trace_pencil_coeff_slope (hg : G.PosDef) (ht : Θ.PosSemidef)
    (ep : ∀ t : ℝ, 0 < t → p.eval t = (G + t • Θ).det.re)
    (er : ∀ t : ℝ, 0 < t → r.eval t =
      (G + t • Θ).det.re * ((G + t • Θ)⁻¹ * Θ).trace.re) (k : ℕ) :
    r.coeff k = ((k:ℝ)+1) * p.coeff (k+1) := by
  have eq : r = p.derivative := Polynomial.eq_of_infinite_eval_eq r _
    ((Set.Ioi_infinite (0:ℝ)).mono fun t h =>
      (er t h).trans (det_pencil_derivative hg ht ep t h).symm)
  rw [eq,coeff_derivative,mul_comm]

/-- Varying the background G counts the remaining background factors. -/
theorem det_trace_pencil_coeff_base (hg : G.PosDef) (ht : Θ.PosSemidef)
    (ep : ∀ t : ℝ, 0 < t → p.eval t = (G + t • Θ).det.re)
    (er : ∀ t : ℝ, 0 < t → r.eval t =
      (G + t • Θ).det.re * ((G + t • Θ)⁻¹ * G).trace.re) (k : ℕ) :
    r.coeff k = ((Fintype.card ι:ℝ)-k) * p.coeff k := by
  have eq : r = C (Fintype.card ι:ℝ) * p - X * p.derivative := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.Ioi_infinite (0:ℝ)).mono ?_
    intro t h
    have pos := (hg.add_posSemidef (ht.smul (le_of_lt h))).det_pos
    have tr : ((G + t • Θ)⁻¹ * G).trace.re =
        (Fintype.card ι:ℝ) - t * ((G + t • Θ)⁻¹ * Θ).trace.re := by
      have split : G = (G + t • Θ) - t • Θ := (add_sub_cancel_right G _).symm
      conv_lhs => arg 1; arg 1; rhs; rw [split]
      rw [Matrix.mul_sub, nonsing_inv_mul _ pos.ne'.isUnit, Matrix.mul_smul, trace_sub,
        trace_one, trace_smul, Complex.sub_re, Complex.natCast_re, Complex.smul_re, smul_eq_mul]
    rw [Set.mem_ofPred_eq, er t h, tr, eval_sub, eval_mul, eval_C, eval_mul, eval_X,
      ep t h, det_pencil_derivative hg ht ep t h]
    ring
  have c : (X * p.derivative).coeff k = (k:ℝ) * p.coeff k := by
    cases k with
    | zero => simp
    | succ i => rw [coeff_X_mul, coeff_derivative, Nat.cast_succ, mul_comm]
  rw [eq, coeff_sub, coeff_C_mul, c, sub_mul]

/-- A one-sided form bound controls each coefficient separately. There
is no sign restriction on the signed test A or on the scalar L. -/
theorem det_trace_pencil_coeff_le (hg : G.PosDef) (ht : Θ.PosSemidef)
    (ep : ∀ t : ℝ, 0 < t → p.eval t = (G + t • Θ).det.re)
    (er : ∀ t : ℝ, 0 < t → r.eval t =
      (G + t • Θ).det.re * ((G + t • Θ)⁻¹ * A).trace.re)
    {L : ℝ} (ha : ((L:ℂ) • G - A).PosSemidef) (k : ℕ) :
    r.coeff k ≤ L * ((Fintype.card ι:ℝ)-k) * p.coeff k := by
  obtain ⟨q,_,eq⟩ := det_trace_positive_pencil hg ht G
  have c := det_trace_pencil_coeff_nonneg hg ht ha (p := C L * q - r) (by
    intro t h
    rw [eval_sub,eval_mul,eval_C,eq t h,er t h,Matrix.mul_sub,Matrix.mul_smul,trace_sub,
      trace_smul,Complex.sub_re,smul_eq_mul,Complex.re_ofReal_mul]
    ring) k
  rw [coeff_sub, coeff_C_mul, det_trace_pencil_coeff_base hg ht ep eq, ← mul_assoc] at c
  exact sub_nonneg.mp c

end Kahler.MatrixCalculus
