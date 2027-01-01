module

public import Kahler.PluriharmonicSmooth
public import Kahler.CauchyRiemann
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.Tactic.NormNum

/-! # Holomorphic lifts of real pluriharmonic functions

If the real part of a holomorphic one-form is exact, its derivative
is symmetric. A complex primitive on a convex set then has the prescribed
real part up to a real translation. The application to twice the
Wirtinger derivative requires just two real derivatives of the data.
-/
@[expose] public section
namespace Kahler
open Set Filter ComplexHessian ComplexCoordinates
open PotentialChart (complexify smooth_complexify)
open scoped Topology

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {U : Set E} {ω : E → E →L[ℂ] ℂ} {f : E → ℝ} {x : E}
  {F G : E → ℂ}

/-- The real part of the derivative of the form is the real Hessian.
Complex linearity in both arguments also determines its imaginary part. -/
theorem holomorphic_form_symmetric_of_re_exact (dw : DifferentiableAt ℂ ω x)
    (df : ContDiffAt ℝ 2 f x) (eq : ∀ᶠ z in 𝓝 x, ∀ v, (ω z v).re = fderiv ℝ f z v)
    (u v : E) : fderiv ℝ ω x u v = fderiv ℝ ω x v u := by
  have real (a b : E) : (fderiv ℂ ω x a b).re = fderiv ℝ (fderiv ℝ f) x a b := by
    have d := (ContinuousLinearMap.apply ℂ ℂ b).hasFDerivAt.comp x dw.hasFDerivAt
    have e := Complex.reCLM.hasFDerivAt.comp x (d.restrictScalars ℝ)
    have dd := (df.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have r := (ContinuousLinearMap.apply ℝ ℝ b).hasFDerivAt.comp x dd.hasFDerivAt
    exact DFunLike.congr_fun ((e.congr_of_eventuallyEq
      (eq.mono fun _ hz => (hz b).symm)).unique r) a
  have sym (a b : E) : (fderiv ℂ ω x a b).re = (fderiv ℂ ω x b a).re :=
    (real a b).trans ((df.isSymmSndFDerivAt (by simp) a b).trans (real b a).symm)
  rw [dw.fderiv_restrictScalars ℝ]
  refine Complex.ext (sym u v) ?_
  simpa only [map_smul, _root_.smul_apply, smul_eq_mul, Complex.I_mul_re,
    neg_inj] using! sym (Complex.I • u) v

/-- Integrate a holomorphic form with prescribed real differential
and choose the real additive constant. The empty set is allowed. -/
theorem exists_primitive_of_re_exact (op : IsOpen U) (cv : Convex ℝ U)
    (dw : DifferentiableOn ℂ ω U) (df : ContDiffOn ℝ 2 f U)
    (eq : ∀ x ∈ U, ∀ v, (ω x v).re = fderiv ℝ f x v) :
    ∃ F : E → ℂ, (∀ x ∈ U, HasFDerivAt F (ω x) x) ∧ ∀ x ∈ U, (F x).re = f x := by
  obtain ⟨P,dP⟩ := cv.exists_forall_hasFDerivAt_of_fderiv_symmetric op
    (dw.restrictScalars ℝ) fun x hx => holomorphic_form_symmetric_of_re_exact
      (dw.differentiableAt (op.mem_nhds hx)) (df.contDiffAt (op.mem_nhds hx))
      ((op.eventually_mem hx).mono eq)
  have d (x : E) (hx : x ∈ U) : HasFDerivAt (Complex.re ∘ P) (fderiv ℝ f x) x := by
    have e := Complex.reCLM.hasFDerivAt.comp x ((dP x hx).restrictScalars ℝ)
    rw [show fderiv ℝ f x = Complex.reCLM.comp ((ω x).restrictScalars ℝ) from
      ContinuousLinearMap.ext fun v => (eq x hx v).symm]
    exact e
  obtain ⟨c,hc⟩ := op.exists_eq_add_of_fderiv_eq cv.isPreconnected
    (show DifferentiableOn ℝ (Complex.re ∘ P) U from
      fun x hx => (d x hx).differentiableAt.differentiableWithinAt)
    (df.differentiableOn (by norm_num)) (fun x hx => (d x hx).fderiv)
  refine ⟨fun x => P x - (c : ℂ),fun x hx => (dP x hx).sub_const _,fun x hx => ?_⟩
  have e : (P x).re = f x + c := hc hx
  rw [Complex.sub_re, Complex.ofReal_re, e, add_sub_cancel_right]

/-- The real part determines a complex derivative at a point. -/
theorem fderiv_eq_of_re_eq (dF : DifferentiableAt ℂ F x) (dG : DifferentiableAt ℂ G x)
    (eq : ∀ᶠ y in 𝓝 x, (F y).re = (G y).re) : fderiv ℂ F x = fderiv ℂ G x := by
  have p := Complex.reCLM.hasFDerivAt.comp x (dF.hasFDerivAt.restrictScalars ℝ)
  have q := Complex.reCLM.hasFDerivAt.comp x (dG.hasFDerivAt.restrictScalars ℝ)
  have real (v : E) : (fderiv ℂ F x v).re = (fderiv ℂ G x v).re :=
    DFunLike.congr_fun (p.unique (q.congr_of_eventuallyEq eq)) v
  refine ContinuousLinearMap.ext fun v => Complex.ext (real v) ?_
  simpa only [map_smul, smul_eq_mul, Complex.I_mul_re, neg_inj] using real (Complex.I • v)

/-- Overlaps can be disconnected, so only a germ of constancy is asserted. -/
theorem sub_eventuallyEq_of_re_eq (op : IsOpen U) (dF : DifferentiableOn ℂ F U)
    (dG : DifferentiableOn ℂ G U) (eq : ∀ y ∈ U, (F y).re = (G y).re) (hx : x ∈ U) :
    (F - G) =ᶠ[𝓝 x] fun _ => F x - G x := by
  have zero : EqOn (fderiv ℂ (F - G)) 0 U := by
    intro y hy
    have p := dF.differentiableAt (op.mem_nhds hy)
    have q := dG.differentiableAt (op.mem_nhds hy)
    rw [fderiv_sub p q, fderiv_eq_of_re_eq p q ((op.eventually_mem hy).mono eq), sub_self]
    rfl
  have near := op.isOpen_inter_preimage_of_fderiv_eq_zero (dF.sub dG) zero {F x - G x}
  exact (near.eventually_mem ⟨hx,rfl⟩).mono fun _ hz => hz.2

end

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {U : Set (ι → ℂ)} {f : (ι → ℂ) → ℝ} {x : ι → ℂ}
local notation "W" => (ι → ℂ)

theorem two_dzLinear_re (df : DifferentiableAt ℝ f x) (v : W) :
    (((2 : ℂ) • dzLinear (complexify f) x) v).re = fderiv ℝ f x v := by
  rw [fderiv_real_apply df]
  simp only [dzLinear, _root_.smul_apply, smul_eq_mul, two_mul, Complex.add_re,
    _root_.sum_apply, ContinuousLinearMap.proj_apply, dotProduct, ScalarHessian.grad,
    mul_comm (v _)]

/-- The holomorphic differential of the desired lift is twice ∂f. -/
theorem two_dzLinear_apply (df : DifferentiableAt ℝ f x) (v : W) :
    ((2 : ℂ) • dzLinear (complexify f) x) v =
      (fderiv ℝ f x v : ℂ) - Complex.I * fderiv ℝ f x (Complex.I • v) := by
  apply Complex.ext
  · rw [two_dzLinear_re df]
    simp
  · have h := two_dzLinear_re df (Complex.I • v)
    rw [map_smul, smul_eq_mul, Complex.I_mul_re] at h
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.I_mul_im, Complex.ofReal_re,
      zero_sub, ← h, neg_neg]

/-- Integrating twice ∂f keeps the full differential of the lift available. -/
theorem exists_primitive_of_gram_zero (op : IsOpen U) (cv : Convex ℝ U)
    (reg : ContDiffOn ℝ 2 f U) (zero : ∀ y ∈ U, gram X Y (complexify f) y = 0) :
    ∃ F : W → ℂ, (∀ y ∈ U, HasFDerivAt F ((2 : ℂ) • dzLinear (complexify f) y) y) ∧
      ∀ y ∈ U, (F y).re = f y := by
  have d : DifferentiableOn ℂ (dzLinear (complexify f)) U :=
    DifferentiableOn.fun_sum fun i _ =>
      (holomorphic_dz_of_gram_zero op (smooth_complexify reg) zero i).smul
        (differentiableOn_const _)
  exact exists_primitive_of_re_exact op cv
    (d.const_smul (2 : ℂ)) reg fun y hy =>
      two_dzLinear_re ((reg.contDiffAt (op.mem_nhds hy)).differentiableAt (by norm_num))

/-- A real C² pluriharmonic function on a convex open set is the real
part of a holomorphic function on that set. -/
theorem exists_holomorphic_of_gram_zero (op : IsOpen U) (cv : Convex ℝ U)
    (reg : ContDiffOn ℝ 2 f U) (zero : ∀ y ∈ U, gram X Y (complexify f) y = 0) :
    ∃ F : W → ℂ, DifferentiableOn ℂ F U ∧ ∀ y ∈ U, (F y).re = f y := by
  obtain ⟨F,hF,eq⟩ := exists_primitive_of_gram_zero op cv reg zero
  exact ⟨F,fun y hy => (hF y hy).differentiableAt.differentiableWithinAt,eq⟩

end Kahler
