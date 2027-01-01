module

public import Kahler.SegmentLength
public import Kahler.ProductGeometry.ProductSpeed

/-! # Lifting a chart edge to the product with a line

Use the same unit interval for the horizontal edge and the affine
vertical interpolation. The two speeds combine in the product norm
before integrating, so no loss occurs at a change of height.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open Set Manifold
open scoped Bundle Manifold ENNReal

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X]
  {a : ComplexCover ι κ X} (k : a.Potential) {l : ℝ}
local notation "P" => ModelWithCorners.prod 𝓘(ℝ, ι → ℂ) 𝓘(ℝ)

theorem product_edist_le_step (hl : 0 < l) {x y : X} {r : ℝ}
    (hr : 0 ≤ r) (edge : k.step x y r) (s t : ℝ) :
    letI := a.realAtlas
    letI := k.productTangentMetric hl
    riemannianEDist P (x,s) (y,t) ≤ ENNReal.ofReal (Real.sqrt ((l*r)^2 + (t-s)^2)) := by
  let := a.realAtlas
  let := k.productTangentMetric hl
  obtain ⟨γ,reg,hx,hy,bound⟩ := k.step_curve hr edge
  let σ (u : ℝ) := s + u * (t-s)
  have ds : ContDiffOn ℝ 1 σ (Icc 0 1) :=
    contDiffOn_const.add (contDiffOn_id.mul contDiffOn_const)
  have lift := reg.prodMk (contMDiffOn_iff_contDiffOn.mpr ds)
  refine edist_le_of_velocity_bound lift (by simp [hx,σ]) (by simp [hy,σ]) ?_
  intro u hu
  have d : HasDerivAt σ (t-s) u := by
    simpa only [one_mul] using ((hasDerivAt_id' u).mul_const (t-s)).const_add s
  rw [k.product_eNorm_velocity hl hu reg ds,
    d.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one u hu)]
  apply ENNReal.ofReal_le_ofReal
  apply Real.sqrt_le_sqrt
  exact add_le_add_left (pow_le_pow_left₀ (mul_nonneg hl.le (k.curveSpeed_nonneg _ _ _))
    (mul_le_mul_of_nonneg_left (bound u hu) hl.le) 2) _

theorem product_edist_le_vertical (hl : 0 < l) (x : X) (s t : ℝ) :
    letI := a.realAtlas
    letI := k.productTangentMetric hl
    riemannianEDist P (x,s) (x,t) ≤ ENNReal.ofReal |t-s| := by
  let := a.realAtlas
  let := k.productTangentMetric hl
  simpa only [mul_zero, zero_pow (by decide : 2 ≠ 0), zero_add, Real.sqrt_sq_eq_abs]
    using k.product_edist_le_step hl le_rfl (k.step_refl x) s t

end Kahler.ComplexCover.Potential
