module

public import Kahler.LinearizedDuality
public import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # The nonlocal pressure term by transposition

Chen–Zheng, Lemmas 5.11–5.13. D is the Laplacian of a test function,
A its complex Hessian contracted against the tensor Ric − ∂∂̄P. This proof avoids approximation in a Hölder norm.
The constant mode of the solution is computed separately.
-/
@[expose] public section
noncomputable section
namespace PCF.ParabolicTheory
open Kahler ContinuousLinearMap
open scoped RealInnerProductSpace

variable {Z H F : Type*} [AddCommGroup Z] [Module ℝ Z]
  [NormedAddCommGroup H] [NormedAddCommGroup F]

section Dual
variable [NormedSpace ℝ H] [NormedSpace ℝ F]

/-- The dual-space part of the Lᵖ argument. Here H, F use the conjugate
exponent q, and w is pairing against vT. The existence of a representing
Lᵖ function is a separate duality statement. -/
theorem weak_dual (D : Z →ₗ[ℝ] H) (A : Z →ₗ[ℝ] F) (w : F →L[ℝ] ℝ)
    {C : ℝ} (hc : 0 ≤ C) (h : ∀ z, ‖A z‖ ≤ C * ‖D z‖) :
    ∃ L : H →L[ℝ] ℝ, ‖L‖ ≤ ‖w‖ * C ∧ ∀ z, L (D z) = w (A z) := by
  let B := A.compLeftInverse D
  have e (z : Z) : B (D.rangeRestrict z) = A z :=
    LinearMap.compLeftInverse_apply_of_bdd _ _ ⟨C,h⟩ z _ rfl
  have b : ‖B‖ ≤ C := by
    apply B.opNorm_le_bound hc
    rintro ⟨_, z, rfl⟩
    change ‖B (D.rangeRestrict z)‖ ≤ C * ‖D z‖
    rw [e]
    exact h z
  obtain ⟨L, hL, k⟩ := exists_extension_norm_eq _ (w.comp B)
  refine ⟨L, k.le.trans ((w.opNorm_comp_le B).trans
    (mul_le_mul_of_nonneg_left b (norm_nonneg _))), fun z => ?_⟩
  exact (hL (D.rangeRestrict z)).trans (congrArg w (e z))

/-- Subtract the new gauge. The norm reflects the actual density in
the new mean, which need not be the Hilbert volume mean. -/
def gauge (m : H →L[ℝ] ℝ) (e : H) : H →L[ℝ] H :=
  ContinuousLinearMap.id ℝ H - m.smulRight e

theorem gauge_apply (m : H →L[ℝ] ℝ) (e h : H) : gauge m e h = h - m h • e := rfl

theorem gauge_normalized {m : H →L[ℝ] ℝ} {e : H} (hm : m e = 1) (x : H) :
    m (gauge m e x) = 0 := by
  rw [gauge_apply, map_sub, map_smul, hm, smul_eq_mul, mul_one, sub_self]

theorem gauge_norm (m : H →L[ℝ] ℝ) (e : H) : ‖gauge m e‖ ≤ 1 + ‖m‖ * ‖e‖ := by
  rw [gauge]
  apply (norm_sub_le _ _).trans
  rw [m.norm_smulRight_apply]
  exact add_le_add_left ContinuousLinearMap.norm_id_le _

end Dual

section Hilbert
variable [InnerProductSpace ℝ H] [InnerProductSpace ℝ F]
  [CompleteSpace H] [CompleteSpace F]

omit [CompleteSpace H] in
/-- For a solution orthogonal to constants the gauge change costs only
‖m‖‖e‖. This gives exactly 1 when m is the original volume mean. -/
theorem gauge_orthogonal {m : H →L[ℝ] ℝ} {e x : H} (hm : m e = 1) (hx : ⟪e,x⟫ = 0) :
    ‖gauge m e x‖ ≤ ‖m‖ * ‖e‖ * ‖x‖ := by
  let w := ‖x‖^2 • e + (m x * ‖e‖^2) • x
  have hx' : ⟪x,e⟫ = 0 := (real_inner_comm _ _).trans hx
  have sq : ‖gauge m e x‖ ^ 2 = ‖x‖^2 + m x^2 * ‖e‖^2 := by
    rw [gauge_apply, ← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      hx, hx']
    simp only [real_inner_self_eq_norm_sq]
    ring
  have mw : m w = ‖gauge m e x‖^2 := by
    simp only [w, map_add, map_smul, smul_eq_mul, hm, sq]
    ring
  have nw : ‖w‖ = ‖e‖ * ‖x‖ * ‖gauge m e x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [← real_inner_self_eq_norm_sq, mul_pow, sq]
    simp only [w, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hx, hx']
    simp only [real_inner_self_eq_norm_sq]
    ring
  rcases (norm_nonneg (gauge m e x)).eq_or_lt with h | h
  · rw [← h]
    positivity
  apply le_of_mul_le_mul_right _ h
  have b := m.le_opNorm w
  rw [mw, Real.norm_of_nonneg (sq_nonneg _), nw, pow_two, ← mul_assoc, ← mul_assoc] at b
  exact b

omit [CompleteSpace H] [CompleteSpace F] in
/-- A single test z with D z = y modulo constants suffices to bound a
given solution y. This does not require uniqueness in the full weak space. -/
theorem weak_single_test {x y e : H} {a v : F} {m : H →L[ℝ] ℝ} {C c : ℝ}
    (hc : 0 ≤ C) (hm : m e = 1) (hy : m y = 0) (hx : ⟪e,x⟫ = 0)
    (h : y = x + c • e) (eq : ⟪x,y⟫ = ⟪a,v⟫) (ha : ‖a‖ ≤ C * ‖x‖) :
    ‖y‖ ≤ ‖m‖ * ‖e‖ * C * ‖v‖ := by
  have b : ‖x‖ ≤ C * ‖v‖ := by
    rcases (norm_nonneg x).eq_or_lt with h₀ | h₀
    · rw [← h₀]
      positivity
    rw [h, inner_add_right, real_inner_smul_right, real_inner_comm e x, hx, mul_zero,
      add_zero, real_inner_self_eq_norm_sq] at eq
    apply le_of_mul_le_mul_right _ h₀
    rw [← sq, eq, mul_right_comm]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
  have g : y = gauge m e x := by
    rw [h, map_add, map_smul, hm, smul_eq_mul, mul_one] at hy
    rw [h, gauge_apply, show c = -m x from by linarith only [hy],
      neg_smul, sub_eq_add_neg]
  rw [g, mul_assoc (‖m‖ * ‖e‖)]
  exact (gauge_orthogonal hm hx).trans (mul_le_mul_of_nonneg_left b (by positivity))

/-- L² existence and a uniform operator bound for every v. An upper bound
on the Hessian norm suffices. The constant e is annihilated by every
test Laplacian. The functional m is the normalized eᴾ-weighted mean. -/
theorem weak_operator (D : Z →ₗ[ℝ] H) (A : Z →ₗ[ℝ] F) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ z, ‖A z‖ ≤ C * ‖D z‖) {m : H →L[ℝ] ℝ} {e : H} (hm : m e = 1)
    (he : ∀ z, ⟪D z,e⟫ = 0) :
    ∃ Q : F →L[ℝ] H, ‖Q‖ ≤ ‖m‖ * ‖e‖ * C ∧
      (∀ v, m (Q v) = 0) ∧ (∀ v z, ⟪D z,Q v⟫ = ⟪A z,v⟫) ∧
      ∀ v η, |⟪η,Q v⟫| ≤ ‖m‖ * ‖e‖ * C * ‖v‖ * ‖η‖ := by
  obtain ⟨U, bu, eq, orth⟩ := weak_adjoint D A hc h
  let Q := (gauge m e).comp U
  have bq : ‖Q‖ ≤ ‖m‖ * ‖e‖ * C := by
    apply Q.opNorm_le_bound (by positivity)
    intro v
    rw [mul_assoc (‖m‖ * ‖e‖)]
    exact (gauge_orthogonal hm (orth e he v)).trans (mul_le_mul_of_nonneg_left
      ((U.le_opNorm v).trans (mul_le_mul_of_nonneg_right bu (norm_nonneg _))) (by positivity))
  refine ⟨Q,bq,fun v => gauge_normalized hm (U v), ?_, ?_⟩
  · intro v z
    rw [show Q v = U v - m (U v) • e from rfl, inner_sub_right, real_inner_smul_right, he,
      mul_zero, sub_zero]
    exact eq v z
  · intro v η
    rw [real_inner_comm]
    apply (abs_real_inner_le_norm _ _).trans
    exact mul_le_mul_of_nonneg_right ((Q.le_opNorm v).trans
      (mul_le_mul_of_nonneg_right bq (norm_nonneg _))) (norm_nonneg _)

omit [CompleteSpace H] in
/-- If weakly harmonic functions are constant then the gauge removes
the kernel, so the operator bound also holds for any classical solution
with the same test identity. -/
theorem weak_unique {e : H} (D : Z →ₗ[ℝ] H)
    (ker : ∀ y, (∀ z, ⟪D z,y⟫ = 0) → ∃ c : ℝ, y = c • e)
    {m : H →L[ℝ] ℝ} (hm : m e = 1) {q q' : H} (hq : m q = 0) (hq' : m q' = 0)
    (h : ∀ z, ⟪D z,q⟫ = ⟪D z,q'⟫) : q = q' := by
  obtain ⟨c, hc⟩ := ker (q-q') (fun z => by rw [inner_sub_right, h, sub_self])
  have k := congrArg m hc
  rw [map_sub, hq, hq', map_smul, hm, smul_eq_mul, mul_one, sub_zero] at k
  exact sub_eq_zero.mp (by rw [hc, ← k, zero_smul])

end Hilbert
end PCF.ParabolicTheory
