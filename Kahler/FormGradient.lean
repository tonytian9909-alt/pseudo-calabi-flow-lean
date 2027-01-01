module

public import Kahler.LinearizedSymmetry
public import Kahler.GradientCofactor
public import Kahler.CoverResolvent
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Testing a locally Hessian form against a squared potential

The rank-one form is defined directly from the complex differential.
The product rule for the half-square and the symmetry of the mixed
Laplacian then give integration by parts with a variable trace.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover
open Filter Matrix MatrixCalculus MeasureTheory ComplexCoordinates ComplexHessian
open PotentialChart (complexify smooth_complexify)
open scoped Topology ComplexOrder Matrix.Norms.Operator

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} {f : M → ℝ}

/-- The rank-one Hermitian form with coefficients ∂ᵢf · ∂̄ⱼf. -/
def Form.gradient (hf : a.Twice f) : a.Form where
  coeff i y := MixedGradient.tensor (ScalarHessian.grad X Y (complexify (f ∘ a.e i)) y)
  cont i := by
    have d {y} (hy : y ∈ (a.e i).source) :=
      (smooth_complexify (hf i)).contDiffAt ((a.e i).open_source.mem_nhds hy)
    have c : ContinuousOn (gradientProduct X Y (complexify (f ∘ a.e i))) (a.e i).source :=
      fun _ hy => (contDiff_gradientProduct X Y (d hy)).continuousAt.continuousWithinAt
    exact c.congr fun _ hy => (gradientProduct_eq_tensor X Y
      ((d hy).differentiableAt (by norm_num)) (Eventually.of_forall fun _ =>
        Complex.conj_ofReal _)).symm
  herm i y _ := (posSemidef_vecMulVec_self_star
    (ScalarHessian.grad X Y (complexify (f ∘ a.e i)) y)).isHermitian
  change := by
    intro i j y hi hj
    have e : complexify (f ∘ a.e i) =ᶠ[𝓝 y] complexify (f ∘ a.e j) ∘ a.tr i j :=
      (a.tr_local hi hj).mono fun _ hz => congrArg (complexify f) hz.symm
    have h : ContDiffAt ℂ 2 (a.tr i j) y := (a.transition i j y hi hj).of_le (by norm_num)
    have d := ((smooth_complexify (hf j)).contDiffAt
      ((a.e j).open_source.mem_nhds (a.tr_mem hj))).differentiableAt (by norm_num)
    rw [ScalarHessian.grad_congr X Y e, (hol h).gradient d, MixedGradient.tensor_mulVec]
    rfl

/-- The product rule in the test space, with no factor of two in the
gradient term. -/
def Test4.halfSquare (v : a.Test4) : a.Test4 :=
  ⟨fun x => v.val x ^ 2 / 2, fun i => ((v.property i).pow 2).div_const _⟩

def Test4.const (a : ComplexCover ι κ M) (c : ℝ) : a.Test4 :=
  ⟨fun _ => c, fun _ => contDiffOn_const⟩

theorem Form.contractTest_const (T : a.Form) (u : a.Potential) (c : ℝ) (x : M) :
    T.contractTest u (Test4.const a c) x = 0 := by
  have e : a.hessian (Test4.const a c).val (a.index x) (a.point x) =
      a.hessian (0 : a.Test4).val (a.index x) (a.point x) := by
    apply gram_congr_const X Y (c := (c : ℂ))
    refine Eventually.of_forall fun _ => ?_
    change (c : ℂ) = ((0 : ℝ) : ℂ) + c
    simp
  have z : T.contractTest u (0 : a.Test4) x = 0 := by rw [map_zero]; rfl
  refine Eq.trans ?_ z
  exact congrArg (relativePair (u.metric (a.index x) (a.point x))
    (T.coeff (a.index x) (a.point x))) e

namespace Potential
variable (u : a.Potential)

def formGradient (T : a.Form) (f : M → ℝ) (x : M) : ℝ :=
  relativePair (u.metric (a.index x) (a.point x)) (T.coeff (a.index x) (a.point x))
    (MixedGradient.tensor (ScalarHessian.grad X Y (complexify (f ∘ a.e (a.index x))) (a.point x)))

theorem continuous_formGradient (T : a.Form) (hf : a.Twice f) :
    Continuous (u.formGradient T f) :=
  T.continuous_contraction (Form.gradient hf) u

theorem continuous_formTrace (T : a.Form) : Continuous (u.formTrace T) := by
  refine ((Form.metric u).continuous_contraction T u).congr fun x => ?_
  change relativePair _ (u.metric _ _) _ = _
  rw [relativePair, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr
    (u.metric_det_pos (a.point_mem x)).ne'), one_mul]
  rfl

theorem contractTest_halfSquare (T : a.Form) (v : a.Test4) (x : M) :
    T.contractTest u (Test4.halfSquare v) x = u.formGradient T v.val x + v.val x * T.contractTest u v x := by
  let i := a.index x
  let y := a.point x
  let p := complexify (v.val ∘ a.e i)
  have d : ContDiffAt ℝ 2 p y := ((smooth_complexify (v.property i)).contDiffAt
    ((a.e i).open_source.mem_nhds (a.point_mem x))).of_le (by norm_num)
  have e : complexify ((Test4.halfSquare v).val ∘ a.e i) = fun z => p z ^ 2 / 2 := by
    funext z
    simp [Test4.halfSquare, complexify, p]
  have h : p y = (v.val x : ℂ) := congrArg (complexify v.val) (a.point_eq x)
  change relativePair (u.metric i y) (T.coeff i y)
    (gram X Y (complexify ((Test4.halfSquare v).val ∘ a.e i)) y) = _
  rw [e, gram_halfSquare X Y d, gradientProduct_eq_tensor X Y (d.differentiableAt (by norm_num))
    (Eventually.of_forall fun _ => Complex.conj_ofReal _), h, relativePair,
    Matrix.mul_add, Matrix.mul_smul, trace_add, trace_smul, Complex.add_re,
    smul_eq_mul, Complex.re_ofReal_mul]
  rfl

theorem laplacian_halfSquare (v : a.Test4) (x : M) :
    u.laplacian (Test4.halfSquare v).val x = v.val x * u.laplacian v.val x + u.gradEnergy v.val x := by
  have h : a.Twice v.val := fun i => (v.property i).of_le (by norm_num)
  have hs : a.Twice (fun y => v.val y ^ 2) := fun i => (h i).pow 2
  have eq : (Test4.halfSquare v).val = fun y => 1/2 * v.val y ^ 2 + 0 * v.val y := by
    funext y
    change v.val y ^ 2 / 2 = _
    ring
  rw [eq, u.laplacian_linear hs h, u.laplacian_sq h]
  ring

theorem formGradient_metric (v : a.Test4) (x : M) :
    u.formGradient (Form.metric u) v.val x = u.gradEnergy v.val x := by
  have eq := u.contractTest_halfSquare (Form.metric u) v x
  rw [Form.contractTest_metric, Form.contractTest_metric, u.laplacian_halfSquare, add_comm] at eq
  exact (add_right_cancel eq).symm

variable [Fintype κ] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure] {T : a.Form}
include w

theorem integral_lapPair_zero (ht : T.LocallyHessian) (v : a.Test4) :
    (∫ x, u.formTrace T x * u.laplacian v.val x - T.contractTest u v x ∂u.volume ν) = 0 := by
  have sym := u.integral_lapPair_symm w ν ht (Test4.const a 1) v
  have lap (x : M) : u.laplacian (Test4.const a 1).val x = 0 := by
    rw [← Form.contractTest_metric, Form.contractTest_const]
  have one (x : M) : (Test4.const a 1).val x = 1 := rfl
  simpa only [one, one_mul, lap, Form.contractTest_const, mul_zero, sub_zero, integral_zero] using sym

/-- The two gradient contributions have opposite signs in the convention
Δ(v²/2) = v Δv + |∂v|². No constant trace hypothesis is required. -/
theorem integral_lapPair_gradient (ht : T.LocallyHessian) (v : a.Test4) :
    (∫ x, v.val x * (u.formTrace T x * u.laplacian v.val x - T.contractTest u v x)
      ∂u.probability ν) = ∫ x, u.formGradient T v.val x - u.formTrace T x * u.gradEnergy v.val x
        ∂u.probability ν := by
  let := u.volume_finite ν
  let L (z : a.Test4) (x : M) := u.formTrace T x * u.laplacian z.val x - T.contractTest u z x
  have reg (z : a.Test4) : a.Twice z.val := fun i => (z.property i).of_le (by norm_num)
  have c (z : a.Test4) : Continuous (L z) :=
    ((u.continuous_formTrace T).mul (u.continuous_laplacian (reg z))).sub
      (T.contractTest u z).continuous
  have eq (x : M) : u.formGradient T v.val x - u.formTrace T x * u.gradEnergy v.val x =
      v.val x * L v x - L (Test4.halfSquare v) x := by
    unfold L
    rw [u.contractTest_halfSquare, u.laplacian_halfSquare]
    ring
  have z : (∫ x, L (Test4.halfSquare v) x ∂u.volume ν) = 0 :=
    u.integral_lapPair_zero w ν ht _
  have h₁ : Integrable (fun x => v.val x * L v x) (u.volume ν) :=
    ((a.continuous_test (reg v)).mul (c v)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h₂ := (c (Test4.halfSquare v)).integrable_of_hasCompactSupport (μ := u.volume ν)
    (HasCompactSupport.of_compactSpace _)
  simp_rw [eq]
  rw [probability, integral_smul_measure, integral_smul_measure, integral_sub h₁ h₂, z, sub_zero]

end Potential
end Kahler.ComplexCover
