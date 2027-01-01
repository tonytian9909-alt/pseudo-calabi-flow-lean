module

public import Kahler.TraceOrder
public import Kahler.CoverSegment
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! # Trace densities along a segment of positive forms

In the frame with k equal to the identity, the density-weighted
trace of k with respect to u is the sum of the principal cofactors
of u. Each cofactor can be bounded by the segment determinant by
keeping the k contribution in one direction and the u contribution
in all other directions. The argument is pointwise and does not
require that the forms belong to the same Kähler class.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open Matrix Set MatrixCalculus ComplexCoordinates
open scoped ComplexOrder

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X]
  {a : ComplexCover ι κ X} (k u : a.Potential) {t : ℝ}

theorem segment_metric_affine (ht : t ∈ Icc (0 : ℝ) 1) {i : κ} {y : ι → ℂ}
    (hy : y ∈ (a.e i).source) :
    (k.segment u t).metric i y = (1 - t) • k.metric i y + t • u.metric i y := by
  rw [k.segment_metric u ht hy, smul_sub, sub_smul, one_smul]
  abel

/-- The frame at the endpoints works for the entire segment. -/
theorem exp_ratio_segment_prod (ht : t ∈ Icc (0 : ℝ) 1) (x : X) :
    Real.exp (k.ratio (k.segment u t) x) = ∏ i, (1 - t + t * (k.frame u x).a i) := by
  let A := jac (k.coordinates u x).map 0
  obtain ⟨_, hu, hk⟩ := (k.frame_metric_germ u x).self_of_nhds
  rw [(k.coordinates u x).center, show (k.frame u x).g 0 = weights (k.frame u x).a
    from (k.frame u x).diag] at hu
  rw [(k.coordinates u x).center, show (k.frame u x).g₀ 0 = 1 from (k.frame u x).base] at hk
  have norm := congrArg (fun B : Matrix ι ι ℂ => B.det.re) hk
  simp only [det_one, Complex.one_re, det_congruence, Complex.re_ofReal_mul] at norm
  have vol := k.exp_ratio_mul (k.segment u t) (a.point_mem x)
  rw [point_eq] at vol
  calc
    _ = (A * (k.segment u t).metric (a.index x) (a.point x) * Aᴴ).det.re := by
      rw [det_congruence, Complex.re_ofReal_mul, ← vol, mul_left_comm, ← norm, mul_one]
    _ = _ := by
      rw [k.segment_metric_affine u ht (a.point_mem x), Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, ← hk, ← hu,
        weights, ← diagonal_one, ← diagonal_smul, ← diagonal_smul, diagonal_add, det_diagonal]
      simp only [Pi.smul_apply, Complex.real_smul, mul_one, ← Complex.ofReal_mul,
        ← Complex.ofReal_add, ← Complex.ofReal_prod, Complex.ofReal_re]

private theorem cofactor_bound {d : ι → ℝ} (hd : ∀ i, 0 < d i)
    (ht : 0 < t) (ht₂ : t ≤ 1 / 2) (i : ι) :
    (d i)⁻¹ * (∏ j, d j) ≤ (t ^ Fintype.card ι)⁻¹ * ∏ j, (1 - t + t * d j) := by
  have hi := Finset.mem_univ i
  have h₁ : t ≤ 1 - t := by linarith
  have h₂ (j : ι) := mul_nonneg ht.le (hd j).le
  have cmp := Finset.prod_le_prod₀ (s := Finset.univ.erase i) (fun j _ => h₂ j)
    (fun j _ => le_add_of_nonneg_left (ht.le.trans h₁))
  rw [Finset.prod_mul_distrib, Finset.prod_const] at cmp
  rw [← Finset.mul_prod_erase _ d hi, inv_mul_cancel_left₀ (hd i).ne',
    le_inv_mul_iff₀ (pow_pos ht _), ← Finset.prod_erase_mul _ _ hi, ← Finset.card_univ,
    ← Finset.card_erase_add_one hi, pow_succ, mul_right_comm]
  exact mul_le_mul cmp (h₁.trans (le_add_of_nonneg_right (h₂ i))) ht.le
    (Finset.prod_nonneg fun j _ => add_nonneg (ht.le.trans h₁) (h₂ j))

/-- Control the trace against the u-volume by the segment volume. -/
theorem mixed_trace_bound (ht : 0 < t) (ht₂ : t ≤ 1 / 2) (x : X) :
    Wedge.trace (k.frame u x).w * Real.exp (k.ratio u x) ≤
      (Fintype.card ι : ℝ) * (t ^ Fintype.card ι)⁻¹ * Real.exp (k.ratio (k.segment u t) x) := by
  have prod : Real.exp (k.ratio u x) = ∏ i, (k.frame u x).a i := by
    simpa using k.exp_ratio_segment_prod u (right_mem_Icc.mpr zero_le_one) x
  rw [k.exp_ratio_segment_prod u ⟨ht.le, by linarith⟩, prod, Wedge.trace,
    Finset.sum_mul, mul_assoc]
  simpa only [NormalPair.w, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => cofactor_bound (k.frame u x).pos ht ht₂ i)

/-- This bound also includes the endpoint t = 0. -/
theorem trace_segment_le (ht : 0 ≤ t) (ht₂ : t ≤ 1 / 2) (x : X) :
    Wedge.trace (k.frame (k.segment u t) x).w ≤ 2 * (Fintype.card ι : ℝ) := by
  let g := k.segment u t
  have h := k.trace_mono g g (r := 1 - t) (by
    intro i y hy
    rw [k.segment_metric_affine u ⟨ht, by linarith⟩ hy, Complex.coe_smul, add_sub_cancel_left]
    exact (u.positive i y hy).posSemidef.smul ht) x
  rw [← g.frame_T_re g, g.frame_T_self] at h
  have nn : 0 ≤ Wedge.trace (k.frame g x).w :=
    Finset.sum_nonneg fun i _ => (k.frame g x).w_nonneg i
  linarith only [h, mul_le_mul_of_nonneg_right ht₂ nn]

end Kahler.ComplexCover.Potential
