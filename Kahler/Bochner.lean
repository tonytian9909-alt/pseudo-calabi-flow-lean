module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Weighted Laplacians and the Bochner calculation in a unitary frame

At a normal coordinate origin the complex Laplacian on functions is
one quarter of the real Euclidean Laplacian in the x,y axes. We compute
both sides with actual Fréchet derivatives. The vector field below can
represent components of ∂P in a unitary frame parallel along rays. The
curvature commutator for that choice is separate from this calculation.
-/
@[expose] public section
noncomputable section
namespace Kahler.Local
open InnerProductSpace Laplacian Filter
open scoped RealInnerProductSpace Topology

variable {E V ι : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup V] [InnerProductSpace ℝ V] {x : E}

def lap (f : E → ℝ) (x : E) : ℝ := Δ f x / 4

def pair (b : OrthonormalBasis ι ℝ E) (f g : E → ℝ) (x : E) : ℝ :=
  (∑ i, fderiv ℝ f x (b i) * fderiv ℝ g x (b i)) / 4

section Derivatives
variable {f g : E → ℝ}

section Aux
omit [FiniteDimensional ℝ E]

private theorem diff {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {u : E → W} (hu : ContDiffAt ℝ 2 u x) :
    DifferentiableAt ℝ (fderiv ℝ u) x :=
  (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero

private theorem second {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {u : E → W} (hu : ContDiffAt ℝ 2 u x) (v : E) :
    (iteratedFDeriv ℝ 2 u x) ![v, v] = fderiv ℝ (fun y => fderiv ℝ u y v) x v := by
  rw [iteratedFDeriv_two_apply, fderiv_clm_apply (diff hu) (differentiableAt_const v)]
  simp

private theorem second_mul (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (v : E) :
    (iteratedFDeriv ℝ 2 (fun y => f y * g y) x) ![v, v] =
      f x * (iteratedFDeriv ℝ 2 g x) ![v, v] + g x * (iteratedFDeriv ℝ 2 f x) ![v, v] +
        2 * (fderiv ℝ f x v * fderiv ℝ g x v) := by
  have eq : (fun y => fderiv ℝ (fun t => f t * g t) y v) =ᶠ[𝓝 x]
      (fun y => f y * fderiv ℝ g y v + g y * fderiv ℝ f y v) := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with y a b
    rw [fderiv_fun_mul (a.differentiableAt (by norm_num)) (b.differentiableAt (by norm_num))]
    rfl
  have a := hf.differentiableAt (by norm_num)
  have b := hg.differentiableAt (by norm_num)
  have c := (diff hf).clm_apply (differentiableAt_const v)
  have d := (diff hg).clm_apply (differentiableAt_const v)
  rw [second (hf.mul hg) v, eq.fderiv_eq, second hf v, second hg v]
  have he := ((a.mul d).hasFDerivAt.add (b.mul c).hasFDerivAt).fderiv
  simp only [Pi.mul_def, Pi.add_def] at he
  rw [he, fderiv_fun_mul a d, fderiv_fun_mul b c]
  simp
  ring

private theorem second_exp (hf : ContDiffAt ℝ 2 f x) (v : E) :
    (iteratedFDeriv ℝ 2 (fun y => Real.exp (f y)) x) ![v, v] =
      Real.exp (f x) * ((iteratedFDeriv ℝ 2 f x) ![v, v] + fderiv ℝ f x v * fderiv ℝ f x v) := by
  have eq : (fun y => fderiv ℝ (fun t => Real.exp (f t)) y v) =ᶠ[𝓝 x]
      (fun y => Real.exp (f y) * fderiv ℝ f y v) := by
    filter_upwards [hf.eventually (by simp)] with y a
    rw [fderiv_exp (a.differentiableAt (by norm_num))]
    rfl
  have a := hf.differentiableAt (by norm_num)
  rw [second hf.exp v, eq.fderiv_eq, second hf v,
    fderiv_fun_mul a.exp ((diff hf).clm_apply (differentiableAt_const v)), fderiv_exp a]
  simp
  ring

end Aux
variable (b : OrthonormalBasis ι ℝ E)

theorem laplacian_mul (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    lap (fun y => f y * g y) x = f x * lap g x + g x * lap f x + 2 * pair b f g x := by
  unfold lap pair
  simp_rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b, second_mul hf hg,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem laplacian_exp (hf : ContDiffAt ℝ 2 f x) :
    lap (fun y => Real.exp (f y)) x = Real.exp (f x) * (lap f x + pair b f f x) := by
  unfold lap pair
  simp_rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b, second_exp hf,
    ← Finset.mul_sum, Finset.sum_add_distrib]
  ring

theorem laplacian_exp_mul (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    lap (fun y => Real.exp (f y) * g y) x =
      Real.exp (f x) * ((lap f x + pair b f f x) * g x + lap g x + 2 * pair b f g x) := by
  rw [laplacian_mul b hf.exp hg, laplacian_exp b hf]
  unfold pair
  rw [fderiv_exp (hf.differentiableAt (by norm_num))]
  simp [mul_assoc, ← Finset.mul_sum]
  ring

end Derivatives

omit [FiniteDimensional ℝ E] in
private theorem norm_sq_deriv {v : E → V} (h : DifferentiableAt ℝ v x) (t : E) :
    fderiv ℝ (fun y => ‖v y‖^2) x t = 2 * ⟪v x, fderiv ℝ v x t⟫ := by
  rw [h.hasFDerivAt.norm_sq.fderiv]
  simp [two_mul]

omit [FiniteDimensional ℝ E] in
private theorem second_norm_sq {v : E → V} (h : ContDiffAt ℝ 2 v x) (t : E) :
    (iteratedFDeriv ℝ 2 (fun y => ‖v y‖^2) x) ![t, t] =
      2 * (⟪v x, (iteratedFDeriv ℝ 2 v x) ![t, t]⟫ + ‖fderiv ℝ v x t‖^2) := by
  have eq : (fun y => fderiv ℝ (fun s => ‖v s‖^2) y t) =ᶠ[𝓝 x]
      (fun y => 2 * ⟪v y, fderiv ℝ v y t⟫) := by
    filter_upwards [h.eventually (by simp)] with y a
    exact norm_sq_deriv (a.differentiableAt (by norm_num)) t
  have a := h.differentiableAt (by norm_num)
  have d := (diff h).clm_apply (differentiableAt_const t)
  rw [second (h.norm_sq ℝ) t, eq.fderiv_eq, second h t,
    fderiv_const_mul (a.inner ℝ d) 2]
  simp [fderiv_inner_apply ℝ a d]

section Basis

variable (b : OrthonormalBasis ι ℝ E)

omit [FiniteDimensional ℝ E] in
theorem pair_self_nonneg (f : E → ℝ) (x : E) : 0 ≤ pair b f f x :=
  div_nonneg (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (by norm_num)

omit [FiniteDimensional ℝ E] in
theorem pair_sq_le (f g : E → ℝ) (x : E) :
    pair b f g x ^ 2 ≤ pair b f f x * pair b g g x := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => fderiv ℝ f x (b i)) (fun i => fderiv ℝ g x (b i))
  unfold pair
  simp only [← sq]
  linarith only [h]

/-- Componentwise Laplacian contracted against the original field. -/
theorem laplacian_norm_sq {v : E → V} (hv : ContDiffAt ℝ 2 v x) :
    lap (fun y => ‖v y‖^2) x = ⟪v x, Δ v x⟫/2 +
      (∑ i, ‖fderiv ℝ v x (b i)‖^2)/2 := by
  unfold lap
  simp_rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b, second_norm_sq hv,
    ← Finset.mul_sum, Finset.sum_add_distrib, inner_sum]
  ring

omit [FiniteDimensional ℝ E] in
private theorem sq_deriv {z : E → ℝ} (hz : DifferentiableAt ℝ z x) (K : ℝ) (t : E) :
    fderiv ℝ (fun y => K * z y ^ 2) x t = 2*K*z x * fderiv ℝ z x t := by
  simp only [sq]
  rw [fderiv_const_mul (hz.fun_mul hz) K, fderiv_fun_mul hz hz]
  simp
  ring

/-- Composition with the weight exp(K z²), for any scalar observable. -/
theorem laplacian_exp_sq_mul {z q : E → ℝ} (hz : ContDiffAt ℝ 2 z x)
    (hq : ContDiffAt ℝ 2 q x) (K : ℝ) :
    lap (fun y => Real.exp (K * z y^2) * q y) x = Real.exp (K * z x^2) *
      ((2*K*pair b z z x + 2*K*z x * lap z x + 4*K^2*z x^2 * pair b z z x) * q x +
        lap q x + 4*K*z x * pair b z q x) := by
  have h : ContDiffAt ℝ 2 (fun y => K * z y^2) x := contDiffAt_const.mul (hz.pow 2)
  have hl : lap (fun y => K * z y^2) x = K * lap (fun y => z y * z y) x := by
    simp only [lap, sq]
    have he := InnerProductSpace.laplacian_smul K (hz.mul hz)
    simp only [Pi.smul_def, smul_eq_mul] at he
    rw [he]
    ring
  rw [laplacian_exp_mul b h hq, hl, laplacian_mul b hz hz]
  unfold pair
  simp_rw [sq_deriv (hz.differentiableAt (by norm_num)) K,
    show ∀ a b : ℝ, (2*K*z x*a)*(2*K*z x*b) = (2*K*z x)^2 * (a*b) from by intros; ring,
    mul_assoc (2*K*z x), ← Finset.mul_sum]
  ring

end Basis

/-- Paired real directions, and multiplication by i on the fibers. The
only property beyond isometry used below is orthogonality of w and Jw. -/
structure UnitaryFrame (ι E V : Type*) [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  basis : OrthonormalBasis (ι ⊕ ι) ℝ E
  J : V →ₗᵢ[ℝ] V
  orthogonal : ∀ w, ⟪w, J w⟫ = 0

namespace UnitaryFrame
variable (b : UnitaryFrame ι E V) (v : E → V) (z : E → ℝ)

/-- A true flag selects the holomorphic derivative (Dx−J Dy)/2.
For v = ∂P these are the pure Hessian entries. -/
def part (hol : Bool) (x : E) (i : ι) : V :=
  (1/2 : ℝ) • (fderiv ℝ v x (b.basis (.inl i)) +
    (if hol then (-1 : ℝ) else 1) • b.J (fderiv ℝ v x (b.basis (.inr i))))

def energy (hol : Bool) (x : E) : ℝ :=
  ∑ i, ‖b.part v hol x i‖^2

/-- Tensor product of the corresponding derivative of z with v. -/
def tensor (hol : Bool) (x : E) (i : ι) : V :=
  (1/2 : ℝ) • (fderiv ℝ z x (b.basis (.inl i)) • v x +
    ((if hol then (-1 : ℝ) else 1) * fderiv ℝ z x (b.basis (.inr i))) • b.J (v x))

def cross (hol : Bool) (x : E) : ℝ :=
  ∑ i, ⟪b.tensor v z hol x i, b.part v hol x i⟫

section
omit [FiniteDimensional ℝ E]

theorem energy_nonneg (hol : Bool) (x : E) : 0 ≤ b.energy v hol x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem energy_add (x : E) :
    b.energy v true x + b.energy v false x =
      (∑ i, ‖fderiv ℝ v x (b.basis i)‖^2)/2 := by
  unfold energy
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [part, ite_true, Bool.false_eq_true, ite_false, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0:ℝ) < 1/2), mul_pow, norm_add_sq_real, real_inner_smul_right,
    LinearIsometry.norm_map]
  norm_num
  ring

private theorem tensor_sq (hol : Bool) (x : E) :
    (∑ i, ‖b.tensor v z hol x i‖^2) = pair b.basis z z x * ‖v x‖^2 := by
  unfold pair
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib, Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases hol <;>
    simp only [tensor, ite_true, Bool.false_eq_true, ite_false, norm_smul,
      Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1/2), norm_add_sq_real,
      real_inner_smul_left, real_inner_smul_right, b.orthogonal, LinearIsometry.norm_map,
      mul_pow, sq_abs] <;> ring

theorem cross_sq_le (hol : Bool) (x : E) :
    b.cross v z hol x ^ 2 ≤ (pair b.basis z z x * ‖v x‖^2) * b.energy v hol x := by
  rw [← b.tensor_sq v z hol x]
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (fun _ _ => sq_nonneg _) (fun _ _ => sq_nonneg _) ?_
  intro i _
  simpa only [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _)
    (abs_real_inner_le_norm (b.tensor v z hol x i) (b.part v hol x i)) 2

theorem cross_add (hv : DifferentiableAt ℝ v x) :
    b.cross v z true x + b.cross v z false x = pair b.basis z (fun y => ‖v y‖^2) x := by
  unfold pair cross
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [part, tensor, ite_true, Bool.false_eq_true, ite_false, norm_sq_deriv hv,
    real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right,
    LinearIsometry.inner_map_map]
  ring
end

/-- Weighted Bochner identity before introducing curvature or a PDE.
The last summand involves the real, componentwise Laplacian of v. -/
theorem bochner (hv : ContDiffAt ℝ 2 v x) (hz : ContDiffAt ℝ 2 z x) (K : ℝ) :
    lap (fun y => Real.exp (K*z y^2) * ‖v y‖^2) x / Real.exp (K*z x^2) =
      (2*K*pair b.basis z z x + 2*K*z x*lap z x +
        4*K^2*z x^2*pair b.basis z z x) * ‖v x‖^2 +
      b.energy v true x + b.energy v false x +
      2*(2*K*z x * b.cross v z true x) + 2*(2*K*z x * b.cross v z false x) +
      ⟪v x, Δ v x⟫/2 := by
  rw [laplacian_exp_sq_mul b.basis hz (hv.norm_sq ℝ) K, mul_div_cancel_left₀ _
    (Real.exp_pos _).ne', laplacian_norm_sq b.basis hv, ← b.energy_add,
    ← b.cross_add v z (hv.differentiableAt (by norm_num))]
  ring

end UnitaryFrame
end Kahler.Local
