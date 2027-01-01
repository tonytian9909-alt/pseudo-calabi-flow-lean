module

public import Kahler.HermitianPull
import Kahler.Dbar.DbarVectorChange

/-! # Hermitian pullbacks in coordinates and on vectors

In the row convention the differential acts on the right. Conjugating
the second vector therefore inserts the adjoint Jacobian on the left.
No invertibility of the differential is used in the equivalence.
-/
@[expose] public section
namespace Kahler
open ComplexCoordinates Matrix
open scoped Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem ComplexCoordinates.pair_of_congruence
    {F : (ι → ℂ) → ι → ℂ} {y : ι → ℂ} (d : DifferentiableAt ℂ F y)
    {A B : Matrix ι ι ℂ} (eq : A = jac F y * B * (jac F y)ᴴ) (v w : ι → ℂ) :
    v ⬝ᵥ (A *ᵥ star w) = fderiv ℂ F y v ⬝ᵥ (B *ᵥ star (fderiv ℂ F y w)) := by
  rw [eq, fderiv_vecMul d v, fderiv_vecMul d w, star_vecMul,
    ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec v]

namespace ComplexCover.Potential.Represents
variable {κ M : Type*} [TopologicalSpace M] {a : ComplexCover ι κ M}
  {b u v : a.Potential} {f g : M → ℝ}

theorem pair_of_metricPull (p : b.Represents u f) (q : b.Represents v g) {σ : C(M,M)}
    (d : a.ComplexDifferentiable σ) (pull : u.MetricPull v σ) :
    (Form.metric b).pullsPerturbation g f σ := by
  intro i j y hi hj
  have mem : a.inCharts σ i j y ∈ (a.e j).source := (a.e j).map_target hj
  apply pair_of_congruence (d.differentiable hi hj)
  change a.testForm b.metric g i y = jac _ _ *
    a.testForm b.metric f j (a.inCharts σ i j y) * _
  simpa only [testForm, q.gram hi, p.gram mem, add_sub_cancel] using pull hi hj

/-- Pulling the metric of u back by σ gives the metric of v.
The source potential g therefore occupies the first pairing slot. -/
theorem metricPull_iff_pair (p : b.Represents u f) (q : b.Represents v g) {σ : C(M,M)}
    (d : a.ComplexDifferentiable σ) :
    u.MetricPull v σ ↔ (Form.metric b).pullsPerturbation g f σ :=
  ⟨p.pair_of_metricPull q d, p.metricPull_of_pair q d⟩

end ComplexCover.Potential.Represents
end Kahler
