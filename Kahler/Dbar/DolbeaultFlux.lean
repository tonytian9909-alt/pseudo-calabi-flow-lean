module

public import Kahler.Dbar.DolbeaultPrimitive
public import Kahler.CutoffCurve
import Mathlib.Tactic.NormNum

/-! # The global real flux of a complex primitive

Only the antiholomorphic differential of the potential enters the
contraction. The common direction differentiates every cutoff, so the
cutoff errors sum to zero even if the potentials do not glue.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Form.DolbeaultPrimitive
open Filter Matrix ComplexCoordinates ComplexHessian MatrixCalculus ScalarHessian MeasureTheory
open PotentialChart (complexify smooth_complexify)
open scoped Topology ContDiff ComplexOrder ComplexConjugate Matrix.Norms.Operator

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} {T : a.Form} (p : T.DolbeaultPrimitive) (b : a.Potential)
  {i j : κ} {y : ι → ℂ} {u : M → ℝ}

def localPair (u : M → ℝ) (i : κ) :=
  RealFlux.pair X Y (fun z => (b.metric i z)⁻¹) (p.f i) (u ∘ a.e i)

def action (u : M → ℝ) (x : M) := p.localPair b u (a.index x) (a.point x)

private theorem localPair_eq (u : M → ℝ) (i : κ) (y : ι → ℂ) :
    p.localPair b u i y = relativeReal (b.metric i y)
      (vecMulVec (grad X Y (complexify (u ∘ a.e i)) y)
        (fun j => dbar (X j) (Y j) (p.f i) y)) := by
  simp only [localPair,RealFlux.pair,RealFlux.coeff,relativeReal,Matrix.trace,diag_apply,
    Matrix.mul_apply,vecMulVec_apply,grad,mul_left_comm]

theorem localPair_change (hu : ∀ l, ContDiffOn ℝ 1 (u ∘ a.e l) (a.e l).source)
    (hi : y ∈ (a.e i).source) (hj : a.e i y ∈ (a.e j).target) :
    p.localPair b u i y = p.localPair b u j (a.tr i j y) := by
  have e : complexify (u ∘ a.e i) =ᶠ[𝓝 y] complexify (u ∘ a.e j) ∘ a.tr i j :=
    (a.tr_local hi hj).mono fun _ hz => congrArg (complexify u) hz.symm
  have h : ContDiffAt ℂ 2 (a.tr i j) y := (a.transition i j y hi hj).of_le (by norm_num)
  have d := ((smooth_complexify (hu j)).contDiffAt
    ((a.e j).open_source.mem_nhds (a.tr_mem hj))).differentiableAt one_ne_zero
  rw [localPair_eq,localPair_eq,grad_congr X Y e,(hol h).gradient d,p.dbar_change hi hj,
    ← vecMul_transpose ((jac (a.tr i j) y).map conj), ← vecMulVec_mul, ← mul_vecMulVec]
  exact congrArg Complex.re (relative_trace_change (a.tr_unit hi hj) (b.congruence hi hj) rfl)

theorem action_chart (hu : ∀ l, ContDiffOn ℝ 1 (u ∘ a.e l) (a.e l).source)
    (hi : y ∈ (a.e i).source) :
    p.action b u (a.e i y) = p.localPair b u i y :=
  (p.localPair_change b hu hi (a.mem (a.e i y))).symm

theorem continuous_action (hu : ∀ l, ContDiffOn ℝ 1 (u ∘ a.e l) (a.e l).source) :
    Continuous (p.action b u) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  obtain ⟨i, hi⟩ := a.covers x
  apply ((a.e i).continuousAt_iff_continuousAt_comp_right hi).mpr
  have m := (a.e i).map_target hi
  have reg : ContDiffAt ℝ 1 (b.metric i) ((a.e i).symm x) :=
    contDiff_gram X Y (b.smooth_at m) (by norm_num)
  have c : ContinuousAt (p.localPair b u i) ((a.e i).symm x) :=
    RealFlux.continuousAt_pair X Y
      (contDiff_inv reg (isUnit_iff_ne_zero.mpr (b.metric_det_pos m).ne'))
      (p.regular m) ((hu i).contDiffAt ((a.e i).open_source.mem_nhds m))
  exact c.congr ((a.e i).open_source.eventually_mem m |>.mono fun _ h => (p.action_chart b hu h).symm)

theorem cofactor_action (hu : ∀ l, ContDiffOn ℝ 1 (u ∘ a.e l) (a.e l).source)
    (hi : y ∈ (a.e i).source) :
    RealFlux.pair X Y (cofactor (b.metric i)) (p.f i) (u ∘ a.e i) y =
      (b.metric i y).det.re * p.action b u (a.e i y) := by
  have e : (b.metric i y).det = ((b.metric i y).det.re : ℂ) :=
    Complex.ext rfl (Complex.pos_iff.mp (b.metric_det_pos hi)).2.symm
  rw [p.action_chart b hu hi,localPair,RealFlux.pair,RealFlux.pair,← Complex.re_ofReal_mul]
  apply congrArg Complex.re
  simp only [RealFlux.coeff,cofactor,Matrix.smul_apply,smul_eq_mul,← e,Finset.mul_sum,
    mul_assoc,mul_left_comm]

variable [Fintype κ] (w : a.Partition)

theorem curve (x : M) :
    ∃ γ : ℝ → M, γ 0 = x ∧ ContinuousAt γ 0 ∧
      ∀ l, HasDerivAt (w.w l ∘ γ) (p.action b (w.w l) x) 0 := by
  let i := a.index x
  let V := RealFlux.coeff X Y (fun z => (b.metric i z)⁻¹) (p.f i)
  have h := RealFlux.cutoff_curve X Y V (χ := w.w) (e := fun l => p.action b (w.w l) x)
    ((a.e i).continuousAt (a.point_mem x))
    (fun l => ((w.cutoff l i).contDiffAt
      ((a.e i).open_source.mem_nhds (a.point_mem x))).differentiableAt one_ne_zero)
    (fun l => rfl)
  rw [show a.e i (a.point x) = x from a.point_eq x] at h
  exact h

end Kahler.ComplexCover.Form.DolbeaultPrimitive
