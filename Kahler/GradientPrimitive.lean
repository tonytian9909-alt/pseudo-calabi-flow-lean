module

public import Kahler.GradientHolomorphic
public import Kahler.HolomorphicSmooth
public import Kahler.JacobianGauge
import Mathlib.Tactic.Ring

/-! # Acting on a local Kähler potential by a holomorphic gradient

If V is the real metric gradient of u and its components are
holomorphic, then V · ∂P − u is holomorphic for each local potential
P. Its real part is pluriharmonic, fixing the factor two in the
real directional derivative of P.
-/
@[expose] public section
noncomputable section
namespace Kahler
open Filter Matrix ComplexHessian ComplexCoordinates
open PotentialChart (complexify smooth_complexify)
open scoped Topology ComplexOrder ComplexConjugate Matrix.Norms.Operator

theorem ComplexHessian.dbar_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U V : E) {z : E} {f g : E → ℂ} (df : DifferentiableAt ℝ f z) (dg : DifferentiableAt ℝ g z) :
    dbar U V (f - g) z = dbar U V f z - dbar U V g z := by
  rw [dbar_eq]
  simpa only [one_mul, neg_one_mul, ← sub_eq_add_neg] using!
    ScalarHessian.dir_linear U V Complex.I 1 (-1) df dg

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "W" => (ι → ℂ)

namespace ComplexCoordinates
variable {U : Set (ι → ℂ)} {V : (ι → ℂ) → ι → ℂ}
  {P u : (ι → ℂ) → ℝ} {z : ι → ℂ}

theorem dbar_vector_potential (dv : DifferentiableAt ℂ V z)
    (dp : ContDiffAt ℝ 2 (complexify P) z) (j : ι) :
    dbar (X j) (Y j) (fun y => V y ⬝ᵥ ScalarHessian.grad X Y (complexify P) y) z =
      (V z ᵥ* gram X Y (complexify P) z) j := by
  let g (i) := dz (X i) (Y i) (complexify P)
  have dg (i) : DifferentiableAt ℝ (g i) z :=
    (contDiff_dz _ _ dp (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have d (i) := ((differentiableAt_pi.mp dv i).restrictScalars ℝ).fun_mul (dg i)
  change dbar (X j) (Y j) (fun y => ∑ i, V y i * g i y) z = _
  calc
    _ = ∑ i, dbar (X j) (Y j) (fun y => V y i * g i y) z := by
      simp only [dbar, fderiv_fun_sum (fun i _ => d i), _root_.sum_apply, Finset.mul_sum,
        ← Finset.sum_add_distrib, Finset.sum_div]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [dbar_mul_holomorphic (differentiableAt_pi.mp dv i) (dg i)]
      unfold g
      rw [← dz_dbar _ _ _ _ dp]
      rfl

theorem holomorphic_gradient_primitive (op : IsOpen U)
    (dv : ∀ y ∈ U, ContDiffAt ℂ 2 V y)
    (dp : ∀ y ∈ U, ContDiffAt ℝ 3 (complexify P) y)
    (du : ∀ y ∈ U, ContDiffAt ℝ 2 (complexify u) y)
    (dual : ∀ y ∈ U, V y ᵥ* gram X Y (complexify P) y =
      star (ScalarHessian.grad X Y (complexify u) y)) :
    ∀ y ∈ U, ContDiffAt ℂ 2 (fun x =>
      V x ⬝ᵥ ScalarHessian.grad X Y (complexify P) x - complexify u x) y := by
  let D := fun x => V x ⬝ᵥ ScalarHessian.grad X Y (complexify P) x
  have d (y) (hy : y ∈ U) : ContDiffAt ℝ 2 D y := by
    refine ContDiffAt.sum fun i _ => ?_
    exact (contDiffAt_pi.mp ((dv y hy).restrict_scalars ℝ) i).mul
      (contDiff_dz _ _ (dp y hy) (by norm_num))
  refine contDiffAt_of_dbar_zero 1 op (fun y hy => (d y hy).sub (du y hy)) ?_
  intro y hy j
  have eq : dbar (X j) (Y j) D y = dbar (X j) (Y j) (complexify u) y := by
    unfold D
    rw [dbar_vector_potential ((dv y hy).differentiableAt (by norm_num))
      ((dp y hy).of_le (by norm_num)), dual y hy, ScalarHessian.dbar_real _ _
      ((du y hy).differentiableAt (by norm_num)) (Eventually.of_forall fun _ =>
        Complex.conj_ofReal _)]
    rfl
  change dbar _ _ (D - complexify u) y = _
  rw [dbar_sub _ _ ((d y hy).differentiableAt (by norm_num))
    ((du y hy).differentiableAt (by norm_num)), eq, sub_self]

/-- An identity of local complex Hessians. The Hamiltonian primitive
is well-defined only modulo the real part of a holomorphic function. -/
theorem gram_half_directional (op : IsOpen U)
    (dv : ∀ y ∈ U, ContDiffAt ℂ 2 V y)
    (dp : ∀ y ∈ U, ContDiffAt ℝ 3 P y)
    (du : ∀ y ∈ U, ContDiffAt ℝ 2 u y)
    (dual : ∀ y ∈ U, V y ᵥ* gram X Y (complexify P) y =
      star (ScalarHessian.grad X Y (complexify u) y)) (hz : z ∈ U) :
    gram X Y (complexify fun y => fderiv ℝ P y (V y) / 2) z = gram X Y (complexify u) z := by
  let h (y : W) := (V y ⬝ᵥ ScalarHessian.grad X Y (complexify P) y - complexify u y) / 2
  have dd (y) (hy : y ∈ U) : ContDiffAt ℝ 2 (complexify u) y :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp _ (du y hy)
  have dh : ContDiffAt ℂ 2 h z := (holomorphic_gradient_primitive op dv
    (fun y hy => Complex.ofRealCLM.contDiff.contDiffAt.comp y (dp y hy)) dd dual z hz).div_const _
  have eq : (complexify fun y => fderiv ℝ P y (V y) / 2) =ᶠ[𝓝 z]
      complexify u + (h + fun y => conj (h y)) := by
    filter_upwards [op.mem_nhds hz] with y hy
    simp only [Pi.add_apply, Complex.add_conj, complexify, h,
      fderiv_real_apply ((dp y hy).differentiableAt (by norm_num)), Complex.div_ofNat_re,
      Complex.sub_re, Complex.ofReal_re, Complex.ofReal_div, Complex.ofReal_sub,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  have re : ContDiffAt ℝ 2 h z := dh.restrict_scalars ℝ
  have reg : ContDiffAt ℝ 2 (h + fun y => conj (h y)) z :=
    re.add (Complex.conjCLE.contDiff.contDiffAt.comp z re)
  rw [gram_congr X Y eq, gram_add X Y (dd z hz) reg, gram_add_conj dh, add_zero]

end ComplexCoordinates

namespace ComplexCover.Potential
variable {κ M : Type*} [TopologicalSpace M] {a : ComplexCover ι κ M}
  (k : a.Potential) {u : M → ℝ} {i : κ} {z : ι → ℂ} (hu : a.Twice u)
  (hol : ∀ i, DifferentiableOn ℂ (k.chartMetricGradient u i) (a.e i).source)
theorem dual_chartMetricGradient_iff (hu : a.Twice u)
    (hi : z ∈ (a.e i).source) (v : W) :
    v ᵥ* k.metric i z = star (ScalarHessian.grad X Y (complexify (u ∘ a.e i)) z) ↔
      k.chartMetricGradient u i z = v := by
  have pos : (k.metric i z).PosDef := k.positive i z hi
  have unit := isUnit_iff_ne_zero.mpr pos.det_pos.ne'
  rw [k.chartMetricGradient_eq hu hi, ← star_injective.eq_iff (a := v ᵥ* k.metric i z),
    star_vecMul, star_star, pos.isHermitian.eq]
  constructor
  · intro h
    rw [← h,mulVec_mulVec, nonsing_inv_mul _ unit, one_mulVec, star_star]
  · intro h
    rw [← h, star_star, mulVec_mulVec, mul_nonsing_inv _ unit, one_mulVec]

include hu hol

theorem gram_gradient_potential (hi : z ∈ (a.e i).source) :
    gram X Y (fun y => fderiv ℝ (k.localPotential i) y
      ((1/2 : ℝ) • k.chartMetricGradient u i y)) z = a.hessian u i z := by
  have op := (a.e i).open_source
  have eq : (fun y => fderiv ℝ (k.localPotential i) y ((1/2 : ℝ) • k.chartMetricGradient u i y))
      =ᶠ[𝓝 z] complexify fun y => fderiv ℝ (k.v i) y (k.chartMetricGradient u i y) / 2 := by
    filter_upwards [op.mem_nhds hi] with y hy
    have dv := ((k.smooth i).contDiffAt (op.mem_nhds hy)).differentiableAt (by norm_num)
    change fderiv ℝ (Complex.ofRealCLM ∘ k.v i) y _ = _
    rw [fderiv_comp _ Complex.ofRealCLM.differentiableAt dv,
      ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply, map_smul]
    simp [complexify, div_eq_inv_mul]
  rw [gram_congr X Y eq]
  refine gram_half_directional (u := u ∘ a.e i) op
    (fun _ hy => ((smooth_of_complex_differentiable op (hol i)).contDiffAt
      (op.mem_nhds hy)).of_le (by simp))
    (fun _ hy => ((k.smooth i).contDiffAt (op.mem_nhds hy)).of_le (by norm_num))
    (fun _ hy => (hu i).contDiffAt (op.mem_nhds hy)) ?_ hi
  intro y hy
  exact (k.dual_chartMetricGradient_iff hu hy _).mpr rfl

end ComplexCover.Potential
end Kahler
