module

public import Kahler.FluxContractions

/-! # Change of frame for the two cofactor fluxes

At a single point let A take holomorphic covector components in the
source frame to components in the target chart. Both the Hessian and
the outer product ∂u ⊗ ∂̄f then transform by B ↦ A B Aᴴ. The density
factor in their contractions is |det A|². The frame can be chosen
independently at each point, with no regularity assumption on A.
-/
@[expose] public section
noncomputable section
namespace Kahler
open Matrix ComplexHessian ScalarHessian
open scoped Matrix.Norms.Operator ComplexConjugate

variable {ι E E' : Type*} [Fintype ι]

namespace MatrixCalculus

theorem trace_congruence (A C B : Matrix ι ι ℂ) :
    (C * (A * B * Aᴴ)).trace = (Aᴴ * C * A * B).trace := by
  rw [trace_mul_cycle']
  simp only [mul_assoc]

variable [DecidableEq ι] {A : Matrix ι ι ℂ}

theorem det_congruence (A G : Matrix ι ι ℂ) :
    (A * G * Aᴴ).det = ((‖A.det‖^2 : ℝ) : ℂ) * G.det := by
  rw [det_mul, det_mul, det_conjTranspose, Complex.star_def, mul_right_comm,
    Complex.mul_conj', Complex.ofReal_pow]

theorem inv_congruence (hA : IsUnit A.det) (G : Matrix ι ι ℂ) :
    Aᴴ * (A * G * Aᴴ)⁻¹ * A = G⁻¹ := by
  have h : Aᴴ * (Aᴴ)⁻¹ = 1 := by
    rw [← conjTranspose_nonsing_inv, ← conjTranspose_mul,
      nonsing_inv_mul _ hA, conjTranspose_one]
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← mul_assoc, h, one_mul,
    mul_assoc, nonsing_inv_mul _ hA, mul_one]

variable {g h : E → Matrix ι ι ℂ} {g' h' : E' → Matrix ι ι ℂ} {x : E} {x' : E'}

/-- Cofactors use the inverse index order, so the adjoint acts on the left. -/
theorem cofactor_change (hA : IsUnit A.det) (hg : g' x' = A * g x * Aᴴ) :
    Aᴴ * cofactor g' x' * A = ((‖A.det‖^2 : ℝ) : ℂ) • cofactor g x := by
  rw [cofactor, cofactor, hg, det_congruence, Matrix.mul_smul, Matrix.smul_mul,
    inv_congruence hA, smul_smul]

/-- The mixed density has the same Jacobian factor as the ordinary density. -/
theorem mixedCofactor_change (hA : IsUnit A.det) (hg : g' x' = A * g x * Aᴴ)
    (hh : h' x' = A * h x * Aᴴ) :
    Aᴴ * mixedCofactor g' h' x' * A =
      ((‖A.det‖^2 : ℝ) : ℂ) • mixedCofactor g h x := by
  have hi : Aᴴ * (g' x')⁻¹ * A = (g x)⁻¹ := by rw [hg, inv_congruence hA]
  have ht : ((g' x')⁻¹ * h' x').trace = ((g x)⁻¹ * h x).trace := by
    rw [hh, trace_congruence, hi]
  have hp : Aᴴ * ((g' x')⁻¹ * h' x' * (g' x')⁻¹) * A =
      (g x)⁻¹ * h x * (g x)⁻¹ := by
    rw [hh, ← hi]
    simp only [mul_assoc]
  simp only [mixedCofactor, Matrix.mul_smul, Matrix.smul_mul, mul_sub, sub_mul, ht, hp, hi]
  rw [hg, det_congruence, smul_smul]

end MatrixCalculus

namespace RealFlux
open MatrixCalculus

/-- Frame data shared by all tests at a point. The first two matrices
are in the source frame, the last two in the fixed chart. -/
structure MetricChange [DecidableEq ι] (G H G' H' : Matrix ι ι ℂ) where
  A : Matrix ι ι ℂ
  unit : IsUnit A.det
  metric : G' = A * G * Aᴴ
  background : H' = A * H * Aᴴ

namespace MetricChange
variable [DecidableEq ι] {G H G' H' : Matrix ι ι ℂ}

/-- For an ordinary cofactor no background metric is needed. -/
def of_metric {A : Matrix ι ι ℂ} (ha : IsUnit A.det) (hg : G' = A * G * Aᴴ) :
    MetricChange G 0 G' 0 := ⟨A, ha, hg, by simp⟩

variable (m : MetricChange G H G' H')

theorem density : G'.det.re = ‖m.A.det‖^2 * G.det.re := by
  conv_lhs => rw [m.metric, det_congruence, Complex.re_ofReal_mul]

include m in
theorem density_pos (h : 0 < G.det.re) : 0 < G'.det.re := by
  rw [m.density]
  exact mul_pos (sq_pos_of_pos (norm_pos_iff.mpr m.unit.ne_zero)) h

include m in
theorem target_unit (h : IsUnit G.det) : IsUnit G'.det := by
  rw [m.metric, det_mul, det_mul, det_conjTranspose]
  exact (m.unit.mul h).mul (m.unit.map (starRingEnd ℂ))

end MetricChange

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- Pointwise transformation laws for a Hessian test and its observable.
The antiholomorphic covector uses the entrywise conjugate of A. -/
structure TestChange (A : Matrix ι ι ℂ)
    (X Y : ι → E) (f u : E → ℂ) (x : E)
    (X' Y' : ι → E') (f' u' : E' → ℂ) (x' : E') : Prop where
  hessian : gram X' Y' f' x' = A * gram X Y f x * Aᴴ
  du : grad X' Y' u' x' = A *ᵥ grad X Y u x
  df : (fun j => dbar (X' j) (Y' j) f' x') =
    A.map conj *ᵥ (fun j => dbar (X j) (Y j) f x)

variable {X Y : ι → E} {f u : E → ℂ} {x : E}
  {X' Y' : ι → E'} {f' u' : E' → ℂ} {x' : E'}
  {C : E → Matrix ι ι ℂ} {C' : E' → Matrix ι ι ℂ}
  {ρ ρ' lap pairing : ℝ}

private theorem along_trace (X Y : ι → E) (C : E → Matrix ι ι ℂ) (f u : E → ℂ) (x : E) :
    (∑ j, ∑ i, dz (X i) (Y i) u x * coeff X Y C f j i x) =
      (C x * vecMulVec (grad X Y u x) (fun j => dbar (X j) (Y j) f x)).trace := by
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, vecMulVec_apply, grad, coeff,
    mul_left_comm]

/-- A common trace computation transports the Hessian and the pairing. -/
theorem Contractions.change {A : Matrix ι ι ℂ} {J : ℝ}
    (c : Contractions X Y C f u x ρ lap pairing)
    (t : TestChange A X Y f u x X' Y' f' u' x')
    (hc : Aᴴ * C' x' * A = (J : ℂ) • C x) (hρ : ρ' = J * ρ) :
    Contractions X' Y' C' f' u' x' ρ' lap pairing := by
  have tr (B : Matrix ι ι ℂ) :
      (C' x' * (A * B * Aᴴ)).trace.re = J * (C x * B).trace.re := by
    rw [trace_congruence, hc, Matrix.smul_mul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  constructor
  · rw [t.hessian, tr, c.hessian, hρ, mul_assoc]
  · have h := c.along
    rw [along_trace] at h
    rw [along_trace, t.du, t.df, ← vecMul_transpose (A.map conj), ← vecMulVec_mul,
      ← mul_vecMulVec]
    change (C' x' * (A * _ * Aᴴ)).trace.re = _
    rw [tr, h, hρ, mul_assoc]

variable [DecidableEq ι] {g h : E → Matrix ι ι ℂ} {g' h' : E' → Matrix ι ι ℂ}

theorem Contractions.cofactor_change {H H' : Matrix ι ι ℂ}
    (c : Contractions X Y (cofactor g) f u x ρ lap pairing)
    (m : MetricChange (g x) H (g' x') H')
    (t : TestChange m.A X Y f u x X' Y' f' u' x')
    (hρ : ρ' = ‖m.A.det‖^2 * ρ) :
    Contractions X' Y' (cofactor g') f' u' x' ρ' lap pairing :=
  c.change t (MatrixCalculus.cofactor_change m.unit m.metric) hρ

theorem Contractions.mixedCofactor_change
    (c : Contractions X Y (mixedCofactor g h) f u x ρ lap pairing)
    (m : MetricChange (g x) (h x) (g' x') (h' x'))
    (t : TestChange m.A X Y f u x X' Y' f' u' x')
    (hρ : ρ' = ‖m.A.det‖^2 * ρ) :
    Contractions X' Y' (mixedCofactor g' h') f' u' x' ρ' lap pairing :=
  c.change t (MatrixCalculus.mixedCofactor_change m.unit m.metric m.background) hρ

end RealFlux
end Kahler
