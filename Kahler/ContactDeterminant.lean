module

public import Kahler.SimultaneousFrame
public import Kahler.FrameContinuity
import Mathlib.Analysis.MeanInequalities

/-! # Determinant bounds at contact points

Only the reference metric is required to be positive definite. The
contact form may have zero eigenvalues, so AM–GM is applied directly
to its spectrum in a frame normalizing the reference metric.
-/
@[expose] public section
namespace Kahler.Contact
open Matrix MatrixCalculus
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G H : Matrix ι ι ℂ}

theorem det_le_trace (hn : 0 < Fintype.card ι) (hh : H.PosSemidef) :
    H.det.re ≤ (H.trace.re / Fintype.card ι) ^ Fintype.card ι := by
  have hp : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast hn
  have h := Real.geom_mean_le_arith_mean Finset.univ (fun _ : ι => (1 : ℝ))
    hh.isHermitian.eigenvalues (fun _ _ => zero_le_one) (by simpa using hp)
    (fun i _ => hh.eigenvalues_nonneg i)
  simp only [Real.rpow_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, one_mul] at h
  have nn : 0 ≤ ∏ i, hh.isHermitian.eigenvalues i :=
    Finset.prod_nonneg fun i _ => hh.eigenvalues_nonneg i
  have e := pow_le_pow_left₀ (Real.rpow_nonneg nn _) h (Fintype.card ι)
  rw [Real.rpow_inv_natCast_pow nn hn.ne'] at e
  rw [hh.isHermitian.det_eq_prod_eigenvalues, hh.isHermitian.trace_eq_sum_eigenvalues,
    ← RCLike.ofReal_prod, ← RCLike.ofReal_sum]
  exact e

/-- A frame normalizing the metric turns the relative determinant into
an ordinary determinant, and likewise for the trace. -/
theorem relative_frame (hg : G.PosDef) (H : Matrix ι ι ℂ) :
    ∃ A : Matrix ι ι ℂ, A * G * Aᴴ = 1 ∧
      (A * H * Aᴴ).det.re = H.det.re / G.det.re ∧
      (A * H * Aᴴ).trace = (G⁻¹ * H).trace := by
  obtain ⟨A,ha,he⟩ := normalizing_frame hg
  refine ⟨A,he,?_,?_⟩
  · have d := congrArg (fun B : Matrix ι ι ℂ => B.det.re) he
    simp only [det_congruence, Complex.re_ofReal_mul, det_one, Complex.one_re] at d
    rw [det_congruence, Complex.re_ofReal_mul, eq_div_iff (Complex.pos_iff.mp hg.det_pos).1.ne',
      mul_right_comm, d, one_mul]
  · simpa only [inv_one, one_mul] using
      relative_trace_change ha he.symm (rfl : A * H * Aᴴ = A * H * Aᴴ)

theorem det_le (hn : 0 < Fintype.card ι) (hg : G.PosDef) (hh : H.PosSemidef) :
    H.det.re / G.det.re ≤ ((G⁻¹ * H).trace.re / Fintype.card ι) ^ Fintype.card ι := by
  obtain ⟨A,_,hd,ht⟩ := relative_frame hg H
  rw [← hd, ← ht]
  exact det_le_trace hn (hh.mul_mul_conjTranspose_same A)

theorem trace_nonneg (hg : G.PosDef) (hh : H.PosSemidef) :
    0 ≤ (G⁻¹ * H).trace.re := by
  obtain ⟨A,_,_,ht⟩ := relative_frame hg H
  rw [← ht]
  exact (Complex.nonneg_iff.mp (hh.mul_mul_conjTranspose_same A).trace_nonneg).1

theorem det_le_of_trace_le (hn : 0 < Fintype.card ι) (hg : G.PosDef) (hh : H.PosSemidef)
    {C : ℝ} (bound : (G⁻¹ * H).trace.re ≤ C * Fintype.card ι) :
    H.det.re / G.det.re ≤ C ^ Fintype.card ι := by
  have hp : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast hn
  exact (det_le hn hg hh).trans (pow_le_pow_left₀ (div_nonneg (trace_nonneg hg hh) hp.le)
    ((div_le_iff₀ hp).mpr bound) _)

end Kahler.Contact
