module

public import Kahler.MetricBallNorm
public import Kahler.RelativeDensity
import Mathlib.Topology.Compactness.Compact
import Mathlib.Analysis.Matrix.Order

/-! # Compact pointwise parameter spaces and positivity on an interior atlas -/
@[expose] public section
namespace Kahler
open Set Topology Metric Matrix
open scoped Matrix.Norms.Operator ComplexOrder

/-- Use the product topology before proving continuity into stronger norms. -/
theorem compact_pointwise_closure {X : Type*} {F : Set (X → ℝ)} {C : ℝ}
    (bound : ∀ f ∈ F, ∀ x, |f x| ≤ C) : IsCompact (closure F) := by
  have sub : F ⊆ {f | ∀ x, f x ∈ Icc (-C) C} :=
    fun f hf x => abs_le.mp (bound f hf x)
  have h := isCompact_pi_infinite (fun _ : X => isCompact_Icc (a := -C) (b := C))
  exact h.of_isClosed_subset isClosed_closure (closure_minimal sub h.isClosed)

namespace ComplexCover
variable {I κ X : Type*} [Fintype I] [DecidableEq I] [TopologicalSpace X]
  {a : ComplexCover I κ X} (w : a.UnitAtlas) (b : a.Potential)

include w in
/-- One positive chart at each point suffices for every chart. -/
theorem UnitAtlas.positive {φ : X → ℝ} (hφ : a.Twice φ)
    (pos : ∀ i, ∀ x ∈ ball 0 1, (b.metric i x + a.hessian φ i x).PosDef) :
    ∀ i y, y ∈ (a.e i).source → (b.metric i y + a.hessian φ i y).PosDef := by
  intro i y hy
  obtain ⟨j,x,hx,eq⟩ := w.cover (a.e i y)
  have src := w.inside j (ball_subset_closedBall hx)
  have mem : a.e i y ∈ (a.e j).target := eq ▸ (a.e j).map_source src
  rw [b.metric_add_hessian_transition hφ hy mem]
  apply PosDef.mul_mul_conjTranspose_same _ (vecMul_injective_of_isUnit
    ((ComplexCoordinates.jac (a.tr i j) y).isUnit_iff_isUnit_det.mpr (a.tr_unit hy mem)))
  rw [tr,Function.comp_apply,← eq,(a.e j).left_inv src]
  exact pos j x hx

end ComplexCover
end Kahler
