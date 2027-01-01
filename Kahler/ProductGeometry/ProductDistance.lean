module

public import Kahler.ProductGeometry.ProductPathLower
public import Kahler.ProductGeometry.ProductSegment
public import Kahler.ProductGeometry.ProductBall
import Kahler.ProductGeometry.ProductChain

/-! # Path distance on the scaled product

The upper bound uses chart chains with vertical increments proportional
to their costs. The lower bound applies to every C¹ path. Neither
direction assumes the existence of minimizing paths.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open Manifold Set MeasureTheory
open scoped Bundle Manifold ENNReal

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace M]
  {a : ComplexCover ι κ M} (k : a.Potential) {l : ℝ}
local notation "J" => 𝓘(ℝ, ι → ℂ)
local notation "P" => (ModelWithCorners.prod J 𝓘(ℝ))

theorem product_riemannianEDist_eq (link : Chain.Linked k.step) (hl : 0 < l)
    (p q : M × ℝ) :
    letI := a.realAtlas
    letI := k.productTangentMetric hl
    riemannianEDist P p q =
      ENNReal.ofReal (Real.sqrt ((l * k.chartDistance p.1 q.1)^2 + (q.2 - p.2)^2)) := by
  let := a.realAtlas
  let := k.productTangentMetric hl
  refine le_antisymm ?_ (k.product_le_riemannianEDist link hl p q)
  exact Chain.product_distance_le (riemannianEDist P) (fun _ _ => riemannianEDist_comm)
    (fun _ _ _ => riemannianEDist_triangle) (fun _ _ _ => k.product_edist_le_step hl)
    (k.product_edist_le_vertical hl) link p.1 q.1 p.2 q.2

/-- The open unit ball of the full product, centered at height zero. -/
def productPathBall (hl : 0 < l) (y : M) : Set (M × ℝ) :=
  letI := a.realAtlas
  letI := k.productTangentMetric hl
  {p | riemannianEDist P (y,(0:ℝ)) p < 1}

theorem productPathBall_eq (link : Chain.Linked k.step) (hl : 0 < l) (y : M) :
    k.productPathBall hl y = productUnitBall (fun x => l * k.chartDistance y x) := by
  let := a.realAtlas
  let := k.productTangentMetric hl
  ext p
  change riemannianEDist P (y,(0:ℝ)) p < 1 ↔ _
  rw [k.product_riemannianEDist_eq link hl, ENNReal.ofReal_lt_one,
    Real.sqrt_lt' zero_lt_one]
  simp [productUnitBall]

/-- Every point at height t is at least |t| away from the center,
with equality directly above or below it. -/
theorem product_height_min (link : Chain.Linked k.step) (hl : 0 < l) (y : M) (t : ℝ) :
    letI := a.realAtlas
    letI := k.productTangentMetric hl
    IsLeast (Set.range (fun x => riemannianEDist P (y,(0:ℝ)) (x,t))) (ENNReal.ofReal |t|) := by
  let := a.realAtlas
  let := k.productTangentMetric hl
  constructor
  · refine ⟨y,?_⟩
    dsimp only
    rw [k.product_riemannianEDist_eq link hl]
    simp [chartDistance, Chain.diag, Real.sqrt_sq_eq_abs]
  rintro _ ⟨x,rfl⟩
  dsimp only
  rw [k.product_riemannianEDist_eq link hl]
  simp only [sub_zero]
  apply ENNReal.ofReal_le_ofReal
  exact (Real.sqrt_sq_eq_abs t).symm.le.trans (Real.sqrt_le_sqrt
    (le_add_of_nonneg_left (sq_nonneg _)))

end Kahler.ComplexCover.Potential
