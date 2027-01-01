module

public import Kahler.LinearizedEnergy
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Tactic.NormNum

/-! # Contracting a test Hessian with a Hermitian form

At fourth order a test function is also an admissible variation of the
metric. Thus the sharp integrated estimate follows from the variation
identity without assuming elliptic regularity.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover
open Matrix ComplexCoordinates ComplexHessian MatrixCalculus MeasureTheory
open PotentialChart (smooth_complexify)
open scoped Topology Matrix.Norms.Operator ComplexOrder

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M}

/-- Test subspace for fourth order integration identities. -/
def Test4 (a : ComplexCover ι κ M) : Submodule ℝ (M → ℝ) where
  carrier := {f | ∀ i, ContDiffOn ℝ 4 (f ∘ a.e i) (a.e i).source}
  zero_mem' _ := contDiffOn_const
  add_mem' hf hg i := (hf i).add (hg i)
  smul_mem' _ _ hf i := contDiffOn_const.mul (hf i)

namespace Form

def metric (b : a.Potential) : a.Form where
  coeff := b.metric
  cont _ _ hy := (contDiff_gram X Y (b.smooth_at hy) (m := 0)
    (by norm_num)).continuousAt.continuousWithinAt
  herm i y hy := (b.positive i y hy).isHermitian
  change := b.congruence

def testHess (z : a.Test4) : a.Form :=
  hess z.val (fun i => (z.property i).of_le (by norm_num))

theorem testHess_linear (z w : a.Test4) (s t : ℝ) {i : κ} {y : ι → ℂ}
    (hy : y ∈ (a.e i).source) :
    (testHess (s • z + t • w)).coeff i y =
      s • (testHess z).coeff i y + t • (testHess w).coeff i y := by
  have d (u : a.Test4) := (smooth_complexify ((u.property i).of_le
    (show 2 ≤ (4 : WithTop ℕ∞) by norm_num))).contDiffAt ((a.e i).open_source.mem_nhds hy)
  exact gram_real_linear X Y s t (d z) (d w)

/-- Contraction using a continuous coefficient form. For the metric of a
cover potential this agrees definitionally with `Form.contraction`. -/
def pair (G D E : a.Form) (x : M) : ℝ :=
  relativePair (G.coeff (a.index x) (a.point x)) (D.coeff (a.index x) (a.point x))
    (E.coeff (a.index x) (a.point x))

theorem pair_test_linear (G T : a.Form) (z w : a.Test4) (s t : ℝ) (x : M) :
    G.pair T (testHess (s • z + t • w)) x =
      s * G.pair T (testHess z) x + t * G.pair T (testHess w) x := by
  simp only [pair, relativePair, testHess_linear z w s t (a.point_mem x),
    Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
    Complex.add_re, Complex.smul_re, smul_eq_mul]

variable (T : a.Form) (b : a.Potential)

private theorem contraction_linear (z w : a.Test4) (s t : ℝ) (x : M) :
    T.contraction (testHess (s • z + t • w)) b x =
      s * T.contraction (testHess z) b x + t * T.contraction (testHess w) b x :=
  pair_test_linear (metric b) T z w s t x

/-- Includes the Laplace operator by taking T to be the metric itself. -/
def contractTest : a.Test4 →ₗ[ℝ] C(M,ℝ) where
  toFun z := ⟨T.contraction (testHess z) b, T.continuous_contraction _ b⟩
  map_add' z w := by
    ext x
    simpa only [one_smul, one_mul] using! T.contraction_linear b z w 1 1 x
  map_smul' s z := by
    ext x
    simpa only [zero_smul, add_zero, zero_mul] using! T.contraction_linear b z z s 0 x

theorem contractTest_metric (z : a.Test4) (x : M) :
    (metric b).contractTest b z x = b.laplacian z.val x := by
  change relativePair _ (b.metric _ _) _ = _
  rw [relativePair, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr
    (b.metric_det_pos (a.point_mem x)).ne'), one_mul]
  rfl

variable [Fintype κ] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
include w

theorem integral_contractTest_sq_le {C : ℝ} (h : ∀ x, T.contraction T b x ≤ C^2)
    (z : a.Test4) :
    (∫ x, T.contractTest b z x ^ 2 ∂b.volume ν) ≤
      C^2 * ∫ x, (metric b).contractTest b z x ^ 2 ∂b.volume ν := by
  let := b.volume_finite ν
  simp_rw [contractTest_metric]
  rw [← b.integral_hessian_sq w ν z.property, ← integral_const_mul]
  have c : Continuous (b.hessianPair z.val z.val) :=
    (testHess z).continuous_contraction (testHess z) b
  apply integral_mono
    (((T.contractTest b z).continuous.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    ((continuous_const.mul c).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  intro x
  exact (T.contraction_sq_le (testHess z) b x).trans
    (mul_le_mul_of_nonneg_right (h x) ((testHess z).contraction_nonneg b x))

end Form
end Kahler.ComplexCover
