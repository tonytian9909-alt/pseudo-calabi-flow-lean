module

public import Kahler.TraceOrder
import Kahler.Pluripotential.ContactVolume
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Volume comparisons for two points of a Kähler segment

Normalize at the intermediate metric G. The eigenvalues of the removed
form tH then belong to [0,1]. The loss in determinant is bounded by
their sum, which is precisely the trace against G.
-/
@[expose] public section
namespace Kahler
open Matrix Set
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace MatrixCalculus

omit [Fintype ι] in
private theorem product_lower (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hq : ∀ i, 0 ≤ 1 - p i) (s : Finset ι) :
    1 - ∑ i ∈ s, p i ≤ ∏ i ∈ s, (1 - p i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (hq i))
    linarith only [mul_nonneg (hp i) (Finset.sum_nonneg (s := s) (fun j _ => hp j))]

/-- The fractional determinant loss from removing a positive form is
at most its trace in the original metric. The remainder can be singular. -/
theorem det_sub_trace_le {G H : Matrix ι ι ℂ} {t : ℝ} (hg : G.PosDef) (hh : H.PosDef)
    (ht : 0 ≤ t) (rem : (G - t • H).PosSemidef) :
    G.det.re ≤ (G - t • H).det.re + t * (G⁻¹ * H).trace.re * G.det.re := by
  obtain ⟨A, d, ha, hd, unit, diag⟩ := simultaneous_frame hg hh
  have chord : A * (G - t • H) * Aᴴ = weights (fun i => 1 - t * d i) := by
    rw [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, unit, diag, weights, weights,
      ← diagonal_one, ← diagonal_smul, diagonal_sub]
    simp only [Pi.smul_apply, Complex.real_smul, Complex.ofReal_sub,
      Complex.ofReal_one, Complex.ofReal_mul]
  have pos (i : ι) : 0 ≤ 1 - t * d i := by
    have h := rem.mul_mul_conjTranspose_same A
    rw [chord] at h
    simpa only [weights, diagonal_apply_eq, Complex.ofReal_re] using
      (Complex.nonneg_iff.mp (h.diag_nonneg (i := i))).1
  have tr : (G⁻¹ * H).trace.re = ∑ i, d i := by
    rw [← relative_trace_change ha unit.symm diag.symm, inv_one, one_mul,
      weights, trace_diagonal, Complex.re_sum]
    simp
  have detG : ‖A.det‖^2 * G.det.re = 1 := by
    rw [← Complex.re_ofReal_mul, ← det_congruence, unit, det_one, Complex.one_re]
  have detR : ‖A.det‖^2 * (G - t • H).det.re = ∏ i, (1 - t * d i) := by
    rw [← Complex.re_ofReal_mul, ← det_congruence, chord, weights, det_diagonal,
      ← Complex.ofReal_prod, Complex.ofReal_re]
  have loss := product_lower (fun i => t * d i) (fun i => mul_nonneg ht (hd i).le)
    pos Finset.univ
  rw [← Finset.mul_sum, ← tr, ← detR] at loss
  have bound := mul_le_mul_of_nonneg_right loss (Complex.pos_iff.mp hg.det_pos).1.le
  rw [mul_right_comm (‖A.det‖^2), detG, one_mul, sub_mul, one_mul] at bound
  exact sub_le_iff_le_add.mp bound

end MatrixCalculus

namespace ComplexCover.Potential

variable {κ X : Type*} [TopologicalSpace X] {a : ComplexCover ι κ X}
  (k u : a.Potential) {t : ℝ}

/-- The first term uses (1 − t)ⁿ ≤ 1. The second retains the full
intermediate volume and the trace of the endpoint in that metric. -/
theorem mixed_volume_le (ht : 0 < t) (ht₂ : t ≤ 1 / 2) (x : X) :
    Real.exp (k.ratio (k.segment u t) x) ≤ 1 +
      t * Wedge.trace (u.frame (k.segment u t) x).w * Real.exp (k.ratio (k.segment u t) x) := by
  have hi : t ∈ Icc (0 : ℝ) 1 := ⟨ht.le, by linarith⟩
  have hy := a.point_mem x
  let K := k.metric (a.index x) (a.point x)
  let U := u.metric (a.index x) (a.point x)
  let G := (k.segment u t).metric (a.index x) (a.point x)
  have split : G - t • U = (1 - t) • K := by
    unfold G U K
    rw [k.segment_metric u hi hy, smul_sub, sub_smul, one_smul,
      add_sub_assoc, sub_right_comm, sub_self, zero_sub, sub_eq_add_neg]
  have pos : K.PosDef := k.positive _ _ hy
  have det := (Complex.pos_iff.mp pos.det_pos).1
  have rem : (G - t • U).PosSemidef := by
    rw [split]
    exact pos.posSemidef.smul (sub_nonneg.mpr hi.2)
  have drop := MatrixCalculus.det_sub_trace_le ((k.segment u t).positive _ _ hy)
    (u.positive _ _ hy) ht.le rem
  have small : (G - t • U).det.re ≤ K.det.re := by
    rw [split, det_smul_of_tower, Complex.smul_re, smul_eq_mul]
    exact mul_le_of_le_one_left det.le
      (pow_le_one₀ (sub_nonneg.mpr hi.2) (sub_le_self _ ht.le))
  have ratio := k.exp_ratio (k.segment u t) hy
  rw [point_eq] at ratio
  rw [ratio, ← u.frame_T_re, u.frame_T_center, ← mul_div_assoc]
  refine (div_le_div_of_nonneg_right drop det.le).trans ?_
  rw [add_div]
  exact add_le_add ((div_le_one det).mpr small) le_rfl

/-- Halving the segment parameter costs at most 2ⁿ in density. -/
theorem mixed_volume_half (ht : 0 < t) (ht₂ : t ≤ 1 / 2) (x : X) :
    Real.exp (k.ratio (k.segment u t) x) ≤
      2 ^ Fintype.card ι * Real.exp (k.ratio (k.segment u (t/2)) x) := by
  have hi : t ∈ Icc (0 : ℝ) 1 := ⟨ht.le, by linarith⟩
  have hj : t/2 ∈ Icc (0 : ℝ) 1 := ⟨(half_pos ht).le, by linarith⟩
  have hy := a.point_mem x
  have form : ((k.segment u (t/2)).metric (a.index x) (a.point x) -
      ((1/2 : ℝ) : ℂ) • (k.segment u t).metric (a.index x) (a.point x)).PosSemidef := by
    rw [Complex.coe_smul, k.segment_metric u hj hy, k.segment_metric u hi hy, smul_add,
      smul_smul, show (1/2 : ℝ) * t = t/2 by ring, add_sub_add_right_eq_sub,
      ← one_smul ℝ (k.metric (a.index x) (a.point x)), smul_smul, mul_one, ← sub_smul]
    exact (k.positive _ _ hy).posSemidef.smul (by norm_num)
  have bound := Contact.det_lower_of_sub_posSemidef (by norm_num : (0 : ℝ) < 1/2)
    ((k.segment u t).positive _ _ hy) form
  rw [one_div, inv_pow, inv_mul_le_iff₀ (pow_pos zero_lt_two _)] at bound
  have ratio (s : ℝ) := k.exp_ratio (k.segment u s) hy
  simp only [point_eq] at ratio
  rw [ratio, ratio, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right bound (Complex.pos_iff.mp (k.metric_det_pos hy)).1.le

end ComplexCover.Potential
end Kahler
