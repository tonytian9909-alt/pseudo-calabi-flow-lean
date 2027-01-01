module

public import Kahler.FormGradient
public import Kahler.Dbar.DbarProduct
public import Kahler.GramLinear
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-! # Local complex potentials with holomorphic differences

The real parts give the Hermitian form. The imaginary parts need not
agree, but the antiholomorphic differential of the full potential
must be global. This condition is useful before a global real potential
has been found.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover
open Filter Matrix ComplexCoordinates ComplexHessian MatrixCalculus
open PotentialChart (complexify smooth_complexify)
open scoped Topology ContDiff ComplexOrder ComplexConjugate Matrix.Norms.Operator

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M}
local notation "W" => (ι → ℂ)

structure Form.DolbeaultPrimitive (T : a.Form) where
  f : κ → W → ℂ
  smooth : ∀ i, ContDiffOn ℝ 4 (f i) (a.e i).source
  gram_eq : ∀ i y, y ∈ (a.e i).source →
    T.coeff i y = gram X Y (complexify (Complex.re ∘ f i)) y
  jump : ∀ i j y, y ∈ (a.e i).source → a.e i y ∈ (a.e j).target →
    DifferentiableAt ℂ (f i - f j ∘ a.tr i j) y

namespace Form.DolbeaultPrimitive
variable {T : a.Form} (p : T.DolbeaultPrimitive) (b : a.Potential)
  {i j : κ} {y : ι → ℂ}

include p in
theorem locallyHessian : T.LocallyHessian :=
  ⟨fun i => Complex.re ∘ p.f i,fun i =>
    Complex.reCLM.contDiff.comp_contDiffOn (p.smooth i),p.gram_eq⟩

theorem regular (hi : y ∈ (a.e i).source) : ContDiffAt ℝ 2 (p.f i) y :=
  ((p.smooth i).contDiffAt ((a.e i).open_source.mem_nhds hi)).of_le (by norm_num)

theorem dbar_change (hi : y ∈ (a.e i).source) (hj : a.e i y ∈ (a.e j).target) :
    (fun k => dbar (X k) (Y k) (p.f i) y) =
      (jac (a.tr i j) y).map conj *ᵥ
        (fun k => dbar (X k) (Y k) (p.f j) (a.tr i j y)) := by
  have h : ContDiffAt ℂ 2 (a.tr i j) y := (a.transition i j y hi hj).of_le (by norm_num)
  have d := (p.regular (a.tr_mem hj)).differentiableAt (by norm_num)
  refine Eq.trans ?_ ((hol h).antiholomorphic d)
  funext k
  have zero := dbar_holomorphic (p.jump i j y hi hj) k
  have di := (p.regular hi).differentiableAt (by norm_num)
  have dj := d.comp y ((h.differentiableAt (by norm_num)).restrictScalars ℝ)
  rw [dbar, fderiv_sub di dj] at zero
  let L := fderiv ℝ (p.f i) y
  let D := fderiv ℝ (p.f j ∘ a.tr i j) y
  change (L (X k) - D (X k) + Complex.I * (L (Y k) - D (Y k))) / 2 = 0 at zero
  change (L (X k) + Complex.I * L (Y k)) / 2 = (D (X k) + Complex.I * D (Y k)) / 2
  linear_combination zero

omit [DecidableEq ι] in
private theorem trace_im {A B : Matrix ι ι ℂ} (ha : A.IsHermitian) (hb : B.IsHermitian) :
    (A * B).trace.im = 0 := by
  have e : conj (A * B).trace = (A * B).trace := by
    rw [← Complex.star_def, ← trace_conjTranspose, conjTranspose_mul, ha.eq, hb.eq, trace_mul_comm]
  exact Complex.conj_eq_iff_im.mp e

theorem trace_eq (hi : y ∈ (a.e i).source) :
    relativeReal (b.metric i y) (gram X Y (p.f i) y) =
      relativeReal (b.metric i y) (T.coeff i y) := by
  let R := complexify (Complex.re ∘ p.f i)
  let I := complexify (Complex.im ∘ p.f i)
  have dr : ContDiffAt ℝ 2 R y :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp y
      (Complex.reCLM.contDiff.contDiffAt.comp y (p.regular hi))
  have di : ContDiffAt ℝ 2 I y :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp y
      (Complex.imCLM.contDiff.contDiffAt.comp y (p.regular hi))
  have herm : (gram X Y I y).IsHermitian := by
    ext j k : 1
    exact conj_metric X Y di (fun _ => Complex.conj_ofReal _) k j
  have eq : p.f i = fun z => 1 * R z + Complex.I * I z := by
    funext z
    simp only [R,I,complexify,Function.comp_apply,one_mul,mul_comm Complex.I,Complex.re_add_im]
  rw [eq,gram_linear X Y 1 Complex.I dr di,one_smul,p.gram_eq i y hi]
  simp only [relativeReal,Matrix.mul_add,Matrix.mul_smul,trace_add,trace_smul,
    smul_eq_mul,Complex.add_re,Complex.I_mul_re]
  rw [trace_im (A := (b.metric i y)⁻¹) (b.positive i y hi).inv.isHermitian herm,neg_zero,add_zero]

end Form.DolbeaultPrimitive
end Kahler.ComplexCover
