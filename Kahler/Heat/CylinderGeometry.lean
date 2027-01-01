module

public import Kahler.Heat.CylinderBall
public import Kahler.Heat.CylinderMeasure
public import Kahler.SlabHeight
public import Kahler.ProductGeometry.ProductHessianTrace
public import Kahler.RealDifferential
import Mathlib.Geometry.Manifold.Algebra.Monoid
import Mathlib.Tactic.NormNum

/-! # Geometry needed for an interior estimate on a compact cylinder

A ball centered at height zero is clear of
both faces precisely up to the half-width. No constant here depends on
the scale of the horizontal metric.
-/
@[expose] public section
namespace Kahler
open Set Manifold Bundle
open scoped Manifold ENNReal ContDiff

namespace ComplexCover
variable {ι κ M : Type*} [Fintype ι] [TopologicalSpace M] {a : ComplexCover ι κ M}
local notation "J" => 𝓘(ℝ, ι → ℂ)
local notation "P" => (ModelWithCorners.prod J 𝓘(ℝ))

theorem Twice.exp_lift_contMDiff {W : M → ℝ} (reg : a.Twice W) (α : ℝ) :
    letI := a.realAtlas
    ContMDiff P 𝓘(ℝ) 2 (fun p : M × ℝ => Real.exp (α * p.2) * W p.1) := by
  let := a.realAtlas
  have vert : ContDiff ℝ 2 (fun s : ℝ => Real.exp (α * s)) :=
    (contDiff_const.mul contDiff_id).exp
  have snd : ContMDiff P 𝓘(ℝ) 2 (Prod.snd : M × ℝ → ℝ) := contMDiff_snd
  exact (vert.contMDiff.comp snd).mul (reg.contMDiff.comp contMDiff_fst)

end ComplexCover

namespace ComplexCover.Potential
variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace M]
  {a : ComplexCover ι κ M} (k : a.Potential) {l b : ℝ}
local notation "J" => 𝓘(ℝ, ι → ℂ)
local notation "C" => (ModelWithCorners.prod J (𝓡∂ 1))

def cylinderCenter (y : M) (hb : 0 < b) : M × Icc (-b) b :=
  (y,⟨0,neg_nonpos.mpr hb.le,hb.le⟩)

theorem cylinder_clearance (link : Chain.Linked k.step) (hl : 0 < l) (y : M)
    (hb : 0 < b) (r : ℝ≥0∞) :
    letI := a.realAtlas
    letI := k.productTangentMetric hl
    letI : Fact (-b < b) := ⟨neg_lt_self hb⟩
    letI := Cylinder.tangentMetric J (M := M) (u := -b) (v := b)
    (∀ q ∈ (C).boundary (M × Icc (-b) b), r ≤ riemannianEDist C (cylinderCenter y hb) q) ↔
      r ≤ ENNReal.ofReal b := by
  let := a.realAtlas
  let := k.productTangentMetric hl
  let _ : Fact (-b < b) := ⟨neg_lt_self hb⟩
  exact (Cylinder.boundary_distance_iff J (cylinderCenter y hb) r).trans
    (k.slabBall_interior_iff link hl y hb)

end ComplexCover.Potential
end Kahler
