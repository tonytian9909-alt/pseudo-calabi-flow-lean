module

public import Kahler.Sobolev.SurfaceApproximation
public import Kahler.ComplexHessianMap
public import Kahler.LinearizedForm
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The norm of a Hermitian form in a fixed normal frame

The sum of squares detects vanishing in every chart. The same formula
also passes to a pointwise limit of real second derivatives. No regular
choice of normal frame as the base point varies is needed.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover
open Matrix MatrixCalculus ComplexCoordinates ComplexHessian Filter
open scoped Topology Matrix.Norms.Operator

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M}

namespace Form
variable (T S : a.Form) (b : a.Potential)

def normalCoeff (x : M) : Matrix ι ι ℂ :=
  let A := jac (b.coordinates b x).map 0
  A * T.coeff (a.index x) (a.point x) * Aᴴ

theorem contraction_eq_sum (x : M) :
    T.contraction T b x = ∑ i, ∑ j, ‖T.normalCoeff b x i j‖^2 := by
  obtain ⟨ha,_,hg⟩ := (b.frame_metric_germ b x).self_of_nhds
  rw [(b.coordinates b x).center, show (b.frame b x).g₀ 0 = 1 from (b.frame b x).base] at hg
  have e : (T.normalCoeff b x)ᴴ = T.normalCoeff b x := by
    rw [normalCoeff, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      (T.herm _ _ (a.point_mem x)).eq, mul_assoc]
  rw [← trace_adjoint_re, e]
  have h := relativePair_change ha hg (H' := T.normalCoeff b x)
    (K' := T.normalCoeff b x) (H := T.coeff (a.index x) (a.point x))
    (K := T.coeff (a.index x) (a.point x)) rfl rfl
  rw [relativePair, inv_one, one_mul, mul_one] at h
  exact h.symm

theorem coeff_zero_of_contraction {i : κ} {y : ι → ℂ} (hy : y ∈ (a.e i).source)
    (h : T.contraction T b (a.e i y) = 0) : T.coeff i y = 0 := by
  let x := a.e i y
  rw [T.contraction_eq_sum] at h
  have e : T.normalCoeff b x = 0 := by
    ext j k : 1
    have q := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp h j (Finset.mem_univ _)
    have r := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp q k (Finset.mem_univ _)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp r)
  have unit := (isUnit_iff_isUnit_det _).mpr (b.frame_metric_germ b x).self_of_nhds.1
  have z : T.coeff (a.index x) (a.point x) = 0 := by
    apply unit.mul_left_cancel
    apply ((isUnit_conjTranspose _).mpr unit).mul_right_cancel
    rw [Matrix.mul_zero, Matrix.zero_mul]
    exact e
  rw [T.change hy (a.mem x)]
  change _ * T.coeff (a.index x) (a.point x) * _ = _
  rw [z,Matrix.mul_zero,Matrix.zero_mul]

theorem contraction_diff_self (x : M) :
    (T.diff S).contraction (T.diff S) b x =
      T.contraction T b x + S.contraction S b x - 2 * T.contraction S b x := by
  let G := b.metric (a.index x) (a.point x)
  let H := T.coeff (a.index x) (a.point x)
  let K := S.coeff (a.index x) (a.point x)
  change relativePair G (H-K) (H-K) =
    relativePair G H H + relativePair G K K - 2 * relativePair G H K
  rw [relativePair_sub, relativePair_comm G (H-K) H, relativePair_comm G (H-K) K,
    relativePair_sub, relativePair_sub, relativePair_comm G K H]
  ring

theorem normalCoeff_diff (x : M) :
    (T.diff S).normalCoeff b x = T.normalCoeff b x - S.normalCoeff b x := by
  simp only [normalCoeff,diff,Pi.sub_apply,Matrix.mul_sub,Matrix.sub_mul]


variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
open MeasureTheory

/-- Rigidity from a full-support measure. Chartwise equality is asserted
only on the chart source, where the gluing and Hermitian laws hold. -/
theorem coeff_eq_of_integral_diff_nonpos {μ : Measure M} [IsFiniteMeasure μ]
    [μ.IsOpenPosMeasure]
    (h : (∫ x, (T.diff S).contraction (T.diff S) b x ∂μ) ≤ 0)
    (i : κ) (y : ι → ℂ) (hy : y ∈ (a.e i).source) : T.coeff i y = S.coeff i y := by
  let D := T.diff S
  have c := D.continuous_contraction D b
  have van : D.contraction D b = 0 := by
    apply (c.ae_eq_iff_eq μ continuous_zero).mp
    exact (integral_eq_zero_iff_of_nonneg (D.contraction_nonneg b)
      (c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp
        (h.antisymm (integral_nonneg (D.contraction_nonneg b)))
  exact sub_eq_zero.mp (D.coeff_zero_of_contraction b hy (congrFun van _))


end Form

namespace Potential

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace M]
  {a : ComplexCover ι κ M} (b : a.Potential) {v : M → ℝ}

theorem normalCoeff_hess (hv : a.Twice v) (x : M) :
    (Form.hess v hv).normalCoeff b x = fromRealSecond (b.normalSecond v x) := by
  have h : ContDiffAt ℝ 2 (v ∘ b.param b x) 0 :=
    ((hv (a.index x)).contDiffAt ((a.e _).open_source.mem_nhds
      (b.param_mem b x).self_of_nhds)).comp 0
        (((b.coordinates b x).coord.smooth_at.restrict_scalars ℝ).of_le (by norm_num))
  have e := (b.frame_hessian_germ b hv x).self_of_nhds
  dsimp only at e
  rw [(b.coordinates b x).center] at e
  exact e.symm.trans (gram_eq_fromRealSecond h)

theorem contraction_diff_hess_tendsto (T : a.Form) {u : ℕ → M → ℝ} (hv : a.Twice v)
    (hu : ∀ n, a.Twice (u n)) {x : M}
    (lim : Tendsto (fun n => b.normalSecond (u n) x) atTop (𝓝 (b.normalSecond v x))) :
    Tendsto (fun n => let D := T.diff (Form.hess (u n) (hu n)); D.contraction D b x) atTop
      (𝓝 (let D := T.diff (Form.hess v hv); D.contraction D b x)) := by
  have h : Tendsto (fun n => T.normalCoeff b x - fromRealSecond (b.normalSecond (u n) x))
      atTop (𝓝 (T.normalCoeff b x - fromRealSecond (b.normalSecond v x))) :=
    tendsto_const_nhds.sub ((fromRealSecond.continuous.tendsto _).comp lim)
  simp only [Form.contraction_eq_sum, Form.normalCoeff_diff, b.normalCoeff_hess]
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
  have c : Continuous (fun H : Matrix ι ι ℂ => H i j) := continuous_id.matrix_elem i j
  exact ((c.tendsto _).comp h).norm.pow 2

end Potential


end Kahler.ComplexCover
