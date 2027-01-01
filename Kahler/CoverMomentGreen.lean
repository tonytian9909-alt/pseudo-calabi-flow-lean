module

public import Kahler.CoverProbability
public import Kahler.CoverRicci
public import Kahler.LinearizedGreen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Scalar tests for exponential moments on a Kähler cover

All assertions below are static. They use the actual metric volume, the
chart Hessians of the potentials, and the form lower bound on the Ricci
tensor of the fixed background only.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open Set MeasureTheory Matrix ComplexHessian ComplexCoordinates MatrixCalculus
open PotentialChart (complexify smooth_complexify)
open scoped ComplexOrder Matrix.Norms.Operator

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} {b u : a.Potential} {f g φ : M → ℝ}

/-- Applying the moving Laplacian to a global difference of potentials. -/
theorem Represents.laplacian (h : b.Represents u φ) (x : M) :
    u.laplacian φ x = (Fintype.card ι : ℝ) - ((b.frame u x).T 0).re := by
  have unit := isUnit_iff_ne_zero.mpr (u.metric_det_pos (a.point_mem x)).ne'
  rw [Potential.laplacian, chartLap, h.gram (a.point_mem x), mul_sub,
    nonsing_inv_mul _ unit, trace_sub, Complex.sub_re, frame_T_center]
  simp

theorem laplacian_sub_mul (u : a.Potential) (c : ℝ)
    (hf : ∀ i, ContDiffOn ℝ 2 (f ∘ a.e i) (a.e i).source)
    (hg : ∀ i, ContDiffOn ℝ 2 (g ∘ a.e i) (a.e i).source) (x : M) :
    u.laplacian (fun y => f y - c * g y) x = u.laplacian f x - c * u.laplacian g x := by
  let i := a.index x
  have h := (a.e i).open_source.mem_nhds (a.point_mem x)
  have eq : (fun y => f y - c * g y) ∘ a.e i =
      fun y => 1 * (f ∘ a.e i) y + -c * (g ∘ a.e i) y := by
    funext y
    rw [Function.comp_apply, one_mul, neg_mul, sub_eq_add_neg]
    rfl
  unfold laplacian chartLap
  rw [eq, gram_real_linear X Y 1 (-c) ((smooth_complexify (hf i)).contDiffAt h)
    ((smooth_complexify (hg i)).contDiffAt h), one_smul, neg_smul, ← sub_eq_add_neg,
    mul_sub, Matrix.mul_smul, trace_sub, trace_smul, Complex.sub_re, Complex.smul_re, smul_eq_mul]

/-- A form bound on the background in ordinary chart coordinates
can be contracted against *any* moving metric. -/
theorem traceRicci_lower (b u : a.Potential) {A : ℝ}
    (lower : ∀ i y, y ∈ (a.e i).source →
      (b.chartRicci i y + (A : ℂ) • b.metric i y).PosSemidef)
    (x : M) : -A * ((b.frame u x).T 0).re ≤ (b.frame u x).traceRicci := by
  let s := b.frame u x
  let D := jac (b.coordinates u x).map 0
  have hg := (b.frame_metric_germ u x).self_of_nhds.2.2
  rw [(b.coordinates u x).center, show (b.frame u x).g₀ 0 = 1 from s.base] at hg
  have h := (lower _ _ (a.point_mem x)).mul_mul_conjTranspose_same D
  rw [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, ← hg, ← (b.frame_ricci u x).2] at h
  have ht : s.T 0 = (Wedge.trace s.w : ℂ) := s.value
  change -A * (s.T 0).re ≤ s.traceRicci
  rw [ht, Complex.ofReal_re, s.traceRicci_eq, Wedge.trace, mul_comm, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (s.w_nonneg i)
  have pos := (Complex.nonneg_iff.mp (h.diag_nonneg (i := i))).1
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
    mul_one, Complex.add_re, Complex.ofReal_re] at pos
  exact neg_le_iff_add_nonneg.mpr pos

variable [Fintype κ] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

include w in
theorem exp_laplacian_nonpos (u : a.Potential)
    (hf : ∀ i, ContDiffOn ℝ 2 (f ∘ a.e i) (a.e i).source) :
    (∫ x, Real.exp (f x) * u.laplacian f x ∂u.probability ν) ≤ 0 := by
  have eq := u.green_laplacian w ν hf hf Real.exp Real.exp
    (fun _ => Real.hasDerivAt_exp _) (a.continuous_test hf).rexp
  rw [probability, integral_smul_measure, eq, smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos ENNReal.toReal_nonneg
    (neg_nonpos.mpr (integral_nonneg fun x =>
      mul_nonneg (Real.exp_pos _).le (u.gradEnergy_nonneg f x)))

include w in
/-- The factor exp(F) in a background integral becomes the moving
probability measure. No control on the size of the density is needed. -/
theorem Represents.tilted_nonpos (h : b.Represents u φ) (c : ℝ) :
    let z := fun x => b.ratio u x - c * φ x
    (∫ x, Real.exp (b.ratio u x + z x) *
      (u.laplacian (b.ratio u) x - c * u.laplacian φ x) ∂b.probability ν) ≤ 0 := by
  intro z
  have hp (i) := (h.smooth i).of_le (show (2 : WithTop ℕ∞) ≤ 4 by norm_num)
  have hz (i) : ContDiffOn ℝ 2 (z ∘ a.e i) (a.e i).source :=
    (b.smooth_ratio u i).sub (contDiffOn_const.mul (hp i))
  have sign := exp_laplacian_nonpos w ν u hz
  rw [h.probability_ratio w ν, integral_exp_density (b.continuous_ratio u)] at sign
  simpa only [z, laplacian_sub_mul u c (b.smooth_ratio u) hp, Real.exp_add, mul_assoc] using sign

end Kahler.ComplexCover.Potential
