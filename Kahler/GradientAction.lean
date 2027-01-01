module

public import Kahler.LichnerowiczScale
public import Kahler.CoverLengthTrace
import Kahler.IntegralGram
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # The real action of a complex gradient

The vector field defined by u differentiates v using the metric k.
The volume for its integral may come from a different metric b.
This distinction is needed for testing against a fixed vector field.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open MeasureTheory ComplexHessian
open scoped RealInnerProductSpace

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} (k : a.Potential) {u v w : M → ℝ}

/-- Real part of the Hermitian pairing, half the Riemannian pairing. -/
def gradientAction (u v : M → ℝ) (x : M) : ℝ :=
  (k.frame k x).normalPairing (k.pull k u x) (k.pull k v x)

theorem gradientAction_self (hu : a.Twice u) (x : M) :
    k.gradientAction u u x = k.gradEnergy u x :=
  ((k.frame k x).normalPairing_self _).trans
    (k.frame_normSq_swap k (fun i => (hu i).of_le (by norm_num)) x)

theorem gradientAction_sq_le (hu : a.Twice u) (hv : a.Twice v) (x : M) :
    k.gradientAction u v x ^ 2 ≤ k.gradEnergy u x * k.gradEnergy v x := by
  rw [← k.gradientAction_self hu, ← k.gradientAction_self hv]
  unfold gradientAction
  rw [NormalPair.normalPairing_self, NormalPair.normalPairing_self]
  exact (k.frame k x).normalPairing_gram _ _

theorem gradientAction_smul (u v : M → ℝ) (t : ℝ) (x : M) :
    k.gradientAction u (t • v) x = t * k.gradientAction u v x := by
  simp only [gradientAction, k.pull_smul, NormalPair.normalPairing, NormalPair.component,
    dz_smul, Pi.smul_apply, real_inner_smul_right, Finset.mul_sum]

theorem gradientAction_sub (u : M → ℝ) (hv : a.Twice v) (hw : a.Twice w) (x : M) :
    k.gradientAction u (v - w) x = k.gradientAction u v x - k.gradientAction u w x := by
  have e : k.pull k (v - w) x = k.pull k v x - k.pull k w x := by
    funext y
    simp only [pull, PotentialChart.complexify, Function.comp_apply, Pi.sub_apply,
      Complex.ofReal_sub]
  have dv := (k.smooth_pull k (by norm_num) hv x).differentiableAt (by norm_num)
  have dw := (k.smooth_pull k (by norm_num) hw x).differentiableAt (by norm_num)
  simp only [gradientAction, e, NormalPair.normalPairing, ← Finset.sum_sub_distrib,
    ← inner_sub_right]
  refine Finset.sum_congr rfl fun i _ => congrArg (inner ℝ _) ?_
  change dz _ _ _ 0 = dz _ _ _ 0 - dz _ _ _ 0
  rw [dz, dz, dz, fderiv_sub dv dw]
  simp only [_root_.sub_apply]
  ring

theorem continuous_gradientAction (hu : a.Twice u) (hv : a.Twice v) :
    Continuous (k.gradientAction u v) := by
  have uv : a.Twice (u * v) := fun i => (hu i).mul (hv i)
  refine (((k.continuous_laplacian uv).sub
    (((a.continuous_test hu).mul (k.continuous_laplacian hv)).add
      ((a.continuous_test hv).mul (k.continuous_laplacian hu)))).div_const 2).congr ?_
  intro x
  simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, k.laplacian_product hu hv, gradientAction]
  ring

variable [Fintype κ] [MeasurableSpace M] [BorelSpace M]
  (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure] (b : a.Potential)

def integratedAction (u v : M → ℝ) : ℝ :=
  ∫ x, k.gradientAction u v x ∂b.probability ν

theorem integratedAction_self (hu : a.Twice u) :
    k.integratedAction ν k u u = k.dirichlet ν u := by
  simp only [integratedAction, dirichlet, k.gradientAction_self hu]

theorem integratedAction_smul (u v : M → ℝ) (t : ℝ) :
    k.integratedAction ν b u (t • v) = t * k.integratedAction ν b u v := by
  simp only [integratedAction, gradientAction_smul, integral_const_mul]

variable [CompactSpace M] [Nonempty M]

theorem integratedAction_sub (hu : a.Twice u) (hv : a.Twice v) (hw : a.Twice w) :
    k.integratedAction ν b u (v - w) =
      k.integratedAction ν b u v - k.integratedAction ν b u w := by
  have int {f} (h : a.Twice f) : Integrable (k.gradientAction u f) (b.probability ν) :=
    (k.continuous_gradientAction hu h).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp only [integratedAction, k.gradientAction_sub u hv hw, integral_sub (int hv) (int hw)]


/-- The first factor measures the fixed vector field against the changing
metric. No regularity in the metric parameter is used in this inequality. -/
theorem integratedAction_sq_le (hu : a.Twice u) (hv : a.Twice v) :
    k.integratedAction ν b u v ^ 2 ≤
      (∫ x, k.gradEnergy u x * Wedge.trace (b.frame k x).w ∂b.probability ν) *
        b.dirichlet ν v := by
  have int {f : M → ℝ} (c : Continuous f) : Integrable f (b.probability ν) :=
    c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine integral_gram (int ((k.continuous_gradEnergy hu).mul (b.continuous_trace_frame k)))
    (int (b.continuous_gradEnergy hv)) (int (k.continuous_gradientAction hu hv))
    (fun x => mul_nonneg (k.gradEnergy_nonneg u x)
      (Finset.sum_nonneg fun i _ => (b.frame k x).w_nonneg i)) (b.gradEnergy_nonneg v) ?_
  intro x
  rw [mul_assoc]
  have h := k.length_sq_le_trace b v x
  rw [k.length_energy, b.length_energy] at h
  exact (k.gradientAction_sq_le hu hv x).trans (mul_le_mul_of_nonneg_left h
    (k.gradEnergy_nonneg _ _))

end Kahler.ComplexCover.Potential
