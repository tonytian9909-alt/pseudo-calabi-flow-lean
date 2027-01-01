module

public import Kahler.NormalPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A logarithmic inverse-trace inequality

A lower bisectional bound suffices after combining the two background
curvature terms. To take the logarithm we use the constant product
exp(−H) T. This allows any additive normalization of H.
-/
@[expose] public section
namespace Kahler.NormalPair
open Filter ComplexHessian ScalarHessian
open scoped ComplexConjugate Topology

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  (s : NormalPair ι E)

theorem inverse_trace_pos (hn : 0 < Fintype.card ι) : 0 < Wedge.trace s.w :=
  Finset.sum_pos (fun i _ => inv_pos.mpr (s.pos i))
    (Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp hn))

/-- Contraction of the diagonal Hessian bound in the inverse-trace formula. -/
theorem density_contraction_le {t : ℝ} (hf : ∀ i, t * s.hess s.F i ≤ s.a i) :
    t * (∑ i, s.w i ^ 2 * s.hess s.F i) ≤ Wedge.trace s.w := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (hf i) (sq_nonneg _)).trans_eq ?_
  rw [sq, mul_assoc, w, inv_mul_cancel₀ (s.pos i).ne', mul_one]

private theorem lap_constant_germ {u : E → ℂ} {c : ℂ}
    (h : u =ᶠ[𝓝 s.x] fun _ => c) : s.lap u = 0 := by
  have g := gram_congr s.X s.Y h
  refine Finset.sum_eq_zero fun i _ => ?_
  change s.w i * (gram s.X s.Y u s.x i i).re = 0
  rw [g]
  have d : dbar (s.X i) (s.Y i) (fun _ => c) = fun _ => 0 := by
    funext z
    simp [dbar]
  simp [gram, metric, dz, d]

/-- Chern–Lu in logarithmic form, with diagonal control on the Hessian of
the log density. The scale t need not be bounded from above. -/
theorem lap_log_inverse_trace (hn : 0 < Fintype.card ι) {K t : ℝ}
    (hK : 0 ≤ K) (hr : ∀ i j, -K ≤ s.R i j) (ht : 0 < t)
    (hf : ∀ i, t * s.hess s.F i ≤ s.a i)
    {H : E → ℂ} (hh : ContDiffAt ℝ 2 H s.x)
    (rh : ∀ᶠ z in 𝓝 s.x, conj (H z) = H z)
    {c : ℂ} (he : (fun z => Complex.exp (-H z) * s.T z) =ᶠ[𝓝 s.x] fun _ => c) :
    -1 - ((Fintype.card ι : ℝ) - 1) * K * (t * Wedge.trace s.w) ≤ t * s.lap H := by
  have hw (i : ι) : 0 ≤ s.w i := (inv_pos.mpr (s.pos i)).le
  have neg : s.lap (fun z => -H z) = -s.lap H := by
    simpa only [Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_zero,
      neg_one_mul, zero_mul, add_zero] using! lap_linear s.X s.Y s.w (-1) 0 hh hh
  have realNeg : ∀ᶠ z in 𝓝 s.x, conj (-H z) = -H z :=
    rh.mono fun z hz => (map_neg _ _).trans (congrArg Neg.neg hz)
  have prod := lap_exp_mul s.X s.Y s.w (show ContDiffAt ℝ 2 (fun z => -H z) s.x from hh.neg)
    s.smooth_T realNeg s.real_T
  have gr : grad s.X s.Y s.T s.x = InverseTrace.gradient s.w s.y := funext s.dz_T
  have hz := s.lap_constant_germ he
  have lapT := s.lap_T
  unfold NormalPair.lap at neg hz lapT
  rw [hz, s.value, Complex.ofReal_re, gr, neg, lapT] at prod
  have z := (mul_eq_zero.mp prod.symm).resolve_left (Real.exp_pos _).ne'
  have sq := InverseTrace.square_lower hw (grad s.X s.Y (fun z => -H z) s.x) s.y
  have cr := InverseTrace.curvature_lower hw hK s.symmetry hr
  apply le_of_mul_le_mul_right _ (s.inverse_trace_pos hn)
  unfold NormalPair.lap
  linarith only [congrArg (t * ·) z, mul_le_mul_of_nonneg_left cr ht.le,
    mul_nonneg ht.le sq, s.density_contraction_le hf]

end Kahler.NormalPair
