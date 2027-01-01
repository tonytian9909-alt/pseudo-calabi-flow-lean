module

public import Kahler.PrimitiveForm
public import Kahler.CoverProbability
public import Kahler.FormGradient
import Kahler.IntegralMinimum
import Kahler.VolumeUnits
import Kahler.WeightedAverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A trace criterion for a global ∂∂̄-potential

For a locally exact real (1,1)-form, subtracting the Hessian of a test
does not change the integral of the squared trace minus the squared norm.
Approximation transfers the resulting estimate to classical C² solutions
of the scalar Poisson equation.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open Filter MeasureTheory
open scoped Topology

section Smooth
variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [TopologicalSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {a : ComplexCover ι κ M} (b : a.Potential)
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
  {T : a.Form}

include w in
/-- The L² cost of replacing a form by a global Hessian equals the
squared trace error minus a term independent of the approximant. -/
theorem integral_contraction_diff_testHess (hT : T.LocallyHessian) (v : a.Test4) :
    let D := T.diff (Form.testHess v)
    (∫ x, D.contraction D b x ∂b.volume ν) =
      (∫ x, (b.laplacian v.val x - b.formTrace T x)^2 ∂b.volume ν) -
      ∫ x, (b.formTrace T x)^2 - T.contraction T b x ∂b.volume ν := by
  let := b.volume_finite ν
  let H := Form.testHess v
  have int {f : M → ℝ} (h : Continuous f) : Integrable f (b.volume ν) :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ct := b.continuous_formTrace T
  have cl := b.continuous_laplacian (Test4.twice v)
  have i₁ : Integrable (fun x => b.formTrace T x * b.laplacian v.val x) (b.volume ν) :=
    int (ct.mul cl)
  have i₂ := int (T.contractTest b v).continuous
  have i₃ : Integrable (fun x => (b.formTrace T x)^2) (b.volume ν) := int (ct.pow 2)
  have i₄ := int (T.continuous_contraction T b)
  have i₅ : Integrable (fun x => (b.laplacian v.val x)^2) (b.volume ν) := int (cl.pow 2)
  have i₆ : Integrable (b.hessianPair v.val v.val) (b.volume ν) :=
    int (H.continuous_contraction H b)
  have eq := b.integral_lapPair_zero w ν hT v
  rw [integral_sub i₁ i₂] at eq
  have norm (x : M) :
      (T.diff (Form.testHess v)).contraction (T.diff (Form.testHess v)) b x =
      T.contraction T b x + b.hessianPair v.val v.val x - 2 * T.contractTest b v x :=
    T.contraction_diff_self H b x
  have err (x : M) : (b.laplacian v.val x - b.formTrace T x)^2 =
      (b.laplacian v.val x)^2 + (b.formTrace T x)^2 -
        2 * (b.formTrace T x * b.laplacian v.val x) := by ring
  dsimp only
  simp_rw [norm,err]
  rw [integral_sub (f := fun x => T.contraction T b x + b.hessianPair v.val v.val x)
    (i₄.add i₆) (i₂.const_mul 2),integral_add i₄ i₆,integral_const_mul,
    integral_sub (f := fun x => (b.laplacian v.val x)^2 + (b.formTrace T x)^2)
      (i₅.add i₃) (i₁.const_mul 2),integral_add i₅ i₃,integral_const_mul,integral_sub i₃ i₄,
    b.integral_hessian_sq w ν v.property]
  linarith only [eq]

end Smooth

section Classical
variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {a : ComplexCover ι κ M} (b : a.Potential)
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
  {T : a.Form} {v : M → ℝ}

include w

/-- An a posteriori bound for a C² approximate solution of the trace
equation. No trace equality or cohomological condition is assumed. -/
theorem integral_contraction_diff_hess_le (hT : T.LocallyHessian) (hv : a.Twice v) :
    let D := T.diff (Form.hess v hv)
    (∫ x, D.contraction D b x ∂b.volume ν) ≤
      (∫ x, (b.laplacian v x - b.formTrace T x)^2 ∂b.volume ν) -
      ∫ x, (b.formTrace T x)^2 - T.contraction T b x ∂b.volume ν := by
  let := b.volume_finite ν
  let ε (n : ℕ) := 1 / ((n : ℝ) + 1)
  have zero : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨u,near,lim⟩ := b.approximate_normalSecond hv (fun n => by unfold ε; positivity) zero
  let D (n : ℕ) := T.diff (Form.testHess (u n))
  let F (n : ℕ) := (D n).contraction (D n) b
  let L (n : ℕ) : C(M,ℝ) := ⟨b.laplacian (u n).val,b.continuous_laplacian (Test4.twice _)⟩
  let l : C(M,ℝ) := ⟨b.laplacian v,b.continuous_laplacian hv⟩
  let t : C(M,ℝ) := ⟨b.formTrace T,b.continuous_formTrace T⟩
  have h : Tendsto L atTop (𝓝 l) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) zero
    refine (ContinuousMap.norm_le _ (by unfold ε; positivity)).mpr fun x => ?_
    exact (Real.norm_eq_abs _).trans_le (near n x).2
  have c := ((WeightedAverage.integral (b.volume ν)).continuous.tendsto _).comp
    ((h.sub (tendsto_const_nhds (x := t))).pow 2)
  have cost : Tendsto (fun n => ∫ x, (b.laplacian (u n).val x - b.formTrace T x)^2 ∂b.volume ν)
      atTop (𝓝 (∫ x, (b.laplacian v x - b.formTrace T x)^2 ∂b.volume ν)) := by
    simp only [Function.comp_def, WeightedAverage.integral_apply, pow_apply, sub_apply] at c
    exact c
  refine (integral_le_of_tendsto_ae (F := F)
    (fun n => Eventually.of_forall ((D n).contraction_nonneg b))
    (fun n => ((D n).continuous_contraction (D n) b).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) ?_ ?_).2
  · exact Eventually.of_forall fun x =>
      b.contraction_diff_hess_tendsto T (u := fun n => (u n).val)
        hv (fun n => Test4.twice _) (lim x)
  · exact (cost.sub_const _).congr' (Eventually.of_forall fun n =>
      (b.integral_contraction_diff_testHess w ν hT (u n)).symm)

/-- Recover all components from the trace equation and the vanishing
integral of the second elementary symmetric polynomial (times two). -/
theorem hessian_eq_of_trace_integral (hT : T.LocallyHessian) (hv : a.Twice v)
    (htrace : ∀ x, b.laplacian v x = b.formTrace T x)
    (hzero : (∫ x, (b.formTrace T x)^2 - T.contraction T b x ∂b.volume ν) = 0)
    (i : κ) (y : ι → ℂ) (hy : y ∈ (a.e i).source) :
    a.hessian v i y = T.coeff i y := by
  let := b.volume_finite ν
  let := b.volume_open_pos ν
  have h := b.integral_contraction_diff_hess_le w ν hT hv
  simp [htrace,hzero] at h
  exact (T.coeff_eq_of_integral_diff_nonpos (Form.hess v hv) b h i y hy).symm

/-- Probability normalization of the same criterion. -/
theorem hessian_eq_of_trace_probability (hT : T.LocallyHessian) (hv : a.Twice v)
    (htrace : ∀ x, b.laplacian v x = b.formTrace T x)
    (hzero : (∫ x, (b.formTrace T x)^2 - T.contraction T b x ∂b.probability ν) = 0)
    (i : κ) (y : ι → ℂ) (hy : y ∈ (a.e i).source) :
    a.hessian v i y = T.coeff i y := by
  let : Nonempty M := ⟨a.e i y⟩
  refine b.hessian_eq_of_trace_integral w ν hT hv htrace ?_ i y hy
  rw [← b.inVolumeUnits_probability ν,b.integral_inVolumeUnits,hzero,mul_zero]


end Classical

end Kahler.ComplexCover.Potential
