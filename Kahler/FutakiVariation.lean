module

public import Kahler.ScalarSymmetry
public import Kahler.MovingDirichlet
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Testing the scalar curvature density along a path of potentials

The curve and the test both move. The integrated velocity slot can be
exchanged with the test using symmetry at a single time.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open MeasureTheory Set MatrixCalculus ComplexHessian ComplexCoordinates TimeIntegral
open scoped Topology ComplexOrder Matrix.Norms.Operator

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} {I : Set ℝ} {t : ℝ} {g : ℝ → a.Potential}
  (op : IsOpen I)
  (reg : ∀ i, ContDiffOn ℝ 6 (fun p : ℝ × (ι → ℂ) => (g p.1).v i p.2)
    (I ×ˢ (a.e i).source))

include op reg in
theorem joint_scalarCurvature (i : κ) :
    ContDiffOn ℝ 2 (fun p : ℝ × (ι → ℂ) => (g p.1).scalarCurvature (a.e i p.2))
      (I ×ˢ (a.e i).source) := by
  suffices h : ContDiffOn ℝ 2 (fun p : ℝ × (ι → ℂ) =>
      (((g p.1).metric i p.2)⁻¹ * (g p.1).chartRicci i p.2).trace.re)
        (I ×ˢ (a.e i).source) from
    h.congr fun p hp => (g p.1).traceRicci_chart (g p.1) hp.2
  intro p hp
  have nh := (op.prod (a.e i).open_source).mem_nhds hp
  have d := (joint_metric_order (u := g) (i := i) (m := 4) op
    ((reg i).of_le (by norm_num))).contDiffAt nh
  have dl := contDiff_logDet d
    (Complex.mem_slitPlane_iff.mpr (.inl (Complex.pos_iff.mp ((g p.1).metric_det_pos hp.2)).1))
  have inv := contDiff_inv (d.of_le (show (2 : WithTop ℕ∞) ≤ 4 by norm_num))
    (isUnit_iff_ne_zero.mpr ((g p.1).metric_det_pos hp.2).ne')
  have dr := (joint_gram X Y (u := fun s => logDet ((g s).metric i))
    (t := p.1) (x := p.2) dl).neg
  have trace := (Matrix.traceLinearMap ι ℝ ℂ).toContinuousLinearMap.contDiff.contDiffAt.comp p
    (inv.mul dr)
  exact (Complex.reCLM.contDiff.contDiffAt.comp p trace).contDiffWithinAt

variable [Fintype κ] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [Nonempty M]
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
  {b : a.Potential} {φ : ℝ → M → ℝ}

/-- Pair the scalar curvature defect with the given real potential. -/
def futaki (b : a.Potential) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure] (c : ℝ) (θ : a.Test4) : ℝ :=
  ∫ x, θ.val x * (b.scalarCurvature x - c) ∂b.probability ν

include op reg w in
theorem futaki_deriv (rep : ∀ s ∈ I, b.Represents (g s) (φ s)) (ht : t ∈ I)
    (v : a.Test4) (dg : ∀ i y, y ∈ (a.e i).source →
      HasDerivAt (fun s => (g s).metric i y) (a.hessian v.val i y) t)
    {θ : ℝ → a.Test4} {δ : M → ℝ} (cd : Continuous δ)
    (test : ∀ i, ContDiffOn ℝ 1 (fun p : ℝ × (ι → ℂ) => (θ p.1).val (a.e i p.2))
      (I ×ˢ (a.e i).source))
    (dθ : ∀ x, HasDerivAt (fun s => (θ s).val x) (δ x) t) (c : ℝ) :
    HasDerivAt (fun s => (g s).futaki ν c (θ s))
      (∫ x, δ x * ((g t).scalarCurvature x - c) +
        v.val x * (g t).scalarMeasureVariation c (θ t) x ∂(g t).probability ν) t := by
  let f := fun s x => (θ s).val x * ((g s).scalarCurvature x - c)
  have d := moving_integral_deriv w ν (f := f) op rep
    (fun i => (reg i).of_le (by norm_num)) ht dg
    (fun i => (test i).mul (((joint_scalarCurvature op reg i).of_le one_le_two).sub
      contDiffOn_const))
  have ds (x : M) : HasDerivAt (fun s => (g s).scalarCurvature x)
      ((g t).scalarVariation v x) t := by
    refine scalar_deriv v ?_ dg x
    intro i y hy
    exact (joint_metric_order (u := g) (i := i) op ((reg i).of_le (by norm_num))).contDiffAt
      ((op.prod (a.e i).open_source).mem_nhds (show (t,y) ∈ _ from ⟨ht,hy⟩))
  have regular : (g t).RegularLogVolume := (g t).regularLogVolume_of_six fun i =>
    (reg i).comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hy => ⟨ht,hy⟩)
  have int {h : M → ℝ} (ch : Continuous h) : Integrable h ((g t).probability ν) :=
    ch.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have i₁ := int (cd.mul (((g t).continuous_traceRicci (g t)).sub (continuous_const (y := c))))
  have i₂ (z p : a.Test4) := int ((a.continuous_test (Test4.twice z)).mul
    ((g t).continuous_scalarMeasureVariation c p))
  have point (x) : speed f t x + f t x * (g t).laplacian v.val x =
      δ x * ((g t).scalarCurvature x - c) +
        (θ t).val x * (g t).scalarMeasureVariation c v x := by
    have eq : speed f t x = _ := ((dθ x).mul ((ds x).sub_const c)).deriv
    rw [eq]
    unfold f scalarMeasureVariation
    ring
  simp_rw [point] at d
  erw [integral_add i₁ (i₂ (θ t) v)] at d
  erw [integral_add i₁ (i₂ v (θ t))]
  simp only [Pi.mul_apply] at d
  rw [(g t).integral_scalarMeasureVariation_symm w ν regular c (θ t) v] at d
  exact d

end Kahler.ComplexCover.Potential
