module

public import Kahler.Pluripotential.WeakLevi
public import Kahler.Pluripotential.PlurisubharmonicMax
import Mathlib.Tactic.Linarith

/-! # The complex line test in real coordinates -/
@[expose] public section
namespace Kahler
open ComplexCoordinates ComplexHessian MatrixCalculus InnerProductSpace Laplacian
open PotentialChart (complexify)
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {u : (ι → ℂ) → ℝ} {x : ι → ℂ} {U : Set (ι → ℂ)}

/-- With row coordinates the vector in the Hermitian test is `star v`. -/
theorem lineTrace_eq_laplacian (d : ContDiffAt ℝ 2 u x) (v : ι → ℂ) :
    lineTrace v u x = Δ (fun z : ℂ => u (x + z • v)) 0 := by
  have h := realMetricForm_gram d v v
  have q := gram_quadratic_line d (star v)
  rw [star_star] at q
  rw [realMetricForm_apply, q, Complex.ofReal_re] at h
  unfold lineTrace
  linarith only [h]

theorem continuousPSHOn_iff_lineTrace (op : IsOpen U) (reg : ContDiffOn ℝ 2 u U) :
    ContinuousPSHOn U u ↔ ∀ x ∈ U, ∀ v, 0 ≤ lineTrace v u x := by
  rw [continuousPSHOn_iff_gram op reg]
  refine forall_congr' fun x => forall_congr' fun hx => ?_
  have d := reg.contDiffAt (op.mem_nhds hx)
  simp only [gram_posSemidef_iff_line d, lineTrace_eq_laplacian d]

end Kahler
