module

public import Kahler.ProductGeometry.ProductSlab

/-! # Sharp radius for avoiding the boundary of a product slab

The two boundary components are at the half-width from the central
slice. An open ball can have exactly this radius: a vertical segment
reaches the upper component as soon as the radius is any larger.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open Manifold Set MeasureTheory
open scoped Bundle Manifold ENNReal

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace M]
  {a : ComplexCover ι κ M} (k : a.Potential) {l : ℝ}
local notation "J" => 𝓘(ℝ, ι → ℂ)
local notation "P" => (ModelWithCorners.prod J 𝓘(ℝ))

theorem product_vertical_pathELength (hl : 0 < l) (y : M) (b : ℝ) :
    letI := a.realAtlas
    letI := k.productTangentMetric hl
    pathELength P (fun t : ℝ => (y,t*b)) 0 1 = ENNReal.ofReal |b| := by
  let := a.realAtlas
  let := k.productTangentMetric hl
  have reg : ContMDiffOn 𝓘(ℝ) J 1 (fun _ : ℝ => y) (Icc 0 1) := contMDiffOn_const
  have vert : ContDiffOn ℝ 1 (fun t => t*b) (Icc 0 1) := contDiffOn_id.mul contDiffOn_const
  rw [pathELength_eq_lintegral_mfderivWithin_Icc]
  refine Eq.trans (setLIntegral_congr_fun (g := fun _ => ENNReal.ofReal |b|)
    measurableSet_Icc fun t ht => ?_) (by simp [Real.volume_Icc])
  have d : HasDerivAt (fun t => t*b) b t := by
    simpa only [one_mul] using (hasDerivAt_id' t).mul_const b
  rw [k.product_eNorm_velocity hl ht reg vert,
    d.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
  simp [curveSpeed, Function.comp_def, speed, Real.sqrt_sq_eq_abs]

theorem slabBall_interior_iff (link : Chain.Linked k.step) (hl : 0 < l) (y : M)
    {r : ℝ≥0∞} {b : ℝ} (hb : 0 < b) :
    k.slabBall hl b y r ⊆ univ ×ˢ Ioo (-b) b ↔ r ≤ ENNReal.ofReal b := by
  let := a.realAtlas
  let := k.productTangentMetric hl
  refine ⟨fun inside => le_of_not_gt fun big => ?_,k.slabBall_interior link hl y⟩
  have reg : ContMDiffOn 𝓘(ℝ) J 1 (fun _ : ℝ => y) (Icc 0 1) := contMDiffOn_const
  have vert : ContDiffOn ℝ 1 (fun t => t*b) (Icc 0 1) := contDiffOn_id.mul contDiffOn_const
  have top : (y,b) ∈ k.slabBall hl b y r := by
    refine ⟨fun t => (y,t*b),by simp,by simp,reg.prodMk (contMDiffOn_iff_contDiffOn.mpr vert),?_,?_⟩
    · rwa [k.product_vertical_pathELength hl,abs_of_pos hb]
    · exact fun t ht => ⟨mem_univ _, (neg_nonpos.mpr hb.le).trans (mul_nonneg ht.1 hb.le),
        mul_le_of_le_one_left hb.le ht.2⟩
  exact (lt_irrefl b) (inside top).2.2

end Kahler.ComplexCover.Potential
