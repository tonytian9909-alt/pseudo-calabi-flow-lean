module

public import Kahler.PathBallWithin
public import Kahler.ProductGeometry.ProductDistance

/-! # Balls in a closed slab of a Riemannian product

For radii at most the half-width, every short path from the central
slice stays in the interior. This also verifies the distance-to-boundary
condition without constructing shortest paths.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open Manifold Set MeasureTheory
open scoped Bundle Manifold ENNReal

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace M]
  {a : ComplexCover ι κ M} (k : a.Potential) {l : ℝ}
local notation "J" => 𝓘(ℝ, ι → ℂ)
local notation "P" => (ModelWithCorners.prod J 𝓘(ℝ))

noncomputable def slabBall (hl : 0 < l) (b : ℝ) (y : M) (r : ℝ≥0∞) : Set (M × ℝ) :=
  letI := a.realAtlas
  letI := k.productTangentMetric hl
  pathBallWithin P (univ ×ˢ Icc (-b) b) (y,(0:ℝ)) r

theorem product_ball_interior (link : Chain.Linked k.step) (hl : 0 < l) (y : M)
    {r : ℝ≥0∞} {b : ℝ} (hr : r ≤ ENNReal.ofReal b) :
    letI := a.realAtlas
    letI := k.productTangentMetric hl
    {p | riemannianEDist P (y,(0:ℝ)) p < r} ⊆ univ ×ˢ Ioo (-b) b := by
  let := a.realAtlas
  let := k.productTangentMetric hl
  rintro ⟨x,t⟩ (h : riemannianEDist P (y,(0:ℝ)) (x,t) < r)
  have lower := (k.product_height_min link hl y t).2 (Set.mem_range_self x)
  have ht : |t| < b := lt_of_not_ge fun e =>
    (lower.trans_lt h).not_ge (hr.trans (ENNReal.ofReal_le_ofReal e))
  exact ⟨mem_univ _, abs_lt.mp ht⟩

theorem slabBall_interior (link : Chain.Linked k.step) (hl : 0 < l) (y : M)
    {r : ℝ≥0∞} {b : ℝ} (hr : r ≤ ENNReal.ofReal b) :
    k.slabBall hl b y r ⊆ univ ×ˢ Ioo (-b) b := by
  let := a.realAtlas
  let := k.productTangentMetric hl
  exact pathBallWithin_subset.trans (k.product_ball_interior link hl y hr)

theorem slabBall_one (link : Chain.Linked k.step) (hl : 0 < l) (y : M)
    {b : ℝ} (hb : 1 ≤ b) :
    k.slabBall hl b y 1 = productUnitBall (fun x => l * k.chartDistance y x) := by
  let := a.realAtlas
  let := k.productTangentMetric hl
  have hr : 1 ≤ ENNReal.ofReal b := ENNReal.one_le_ofReal.mpr hb
  refine Eq.trans ?_ (k.productPathBall_eq link hl y)
  exact pathBallWithin_eq ((k.product_ball_interior link hl y hr).trans
    (prod_mono Subset.rfl Ioo_subset_Icc_self))

end Kahler.ComplexCover.Potential
