module

public import Kahler.RelativeDensity

/-! # Openness of positivity for a family of C² perturbations

The first compactness argument controls all unit directions of a
Hermitian form. The second makes the parameter neighbourhood uniform
on the base. No compactness of individual chart domains is required.
-/
@[expose] public section
namespace Kahler
open Matrix Filter Set
open scoped ComplexOrder Topology

variable {ι A : Type*} [Fintype ι] [TopologicalSpace A]

/-- Positivity is open relative to the Hermitian matrices. -/
theorem MatrixCalculus.eventually_posDef {G : A → Matrix ι ι ℂ} {u : A}
    (c : ContinuousAt G u) (herm : ∀ᶠ p in 𝓝 u, (G p).IsHermitian)
    (pos : (G u).PosDef) : ∀ᶠ p in 𝓝 u, (G p).PosDef := by
  have q : Continuous (fun z : Matrix ι ι ℂ × (ι → ℂ) => (star z.2 ⬝ᵥ z.1 *ᵥ z.2).re) :=
    (continuous_snd.star.dotProduct (continuous_fst.matrix_mulVec continuous_snd)).re
  have uniform : ∀ᶠ p in 𝓝 u, ∀ v ∈ Metric.sphere (0 : ι → ℂ) 1,
      0 < (star v ⬝ᵥ G p *ᵥ v).re := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro v hv
    have nz := norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp hv).trans_ne one_ne_zero)
    have pair : ContinuousAt (fun p : A × (ι → ℂ) => (G p.1,p.2)) (u,v) :=
      (c.comp continuousAt_fst).prodMk continuousAt_snd
    exact continuousAt_const.eventually_lt (q.continuousAt.comp pair)
      (Complex.pos_iff.mp (pos.dotProduct_mulVec_pos nz)).1
  filter_upwards [uniform, herm] with p hp h
  refine PosDef.of_dotProduct_mulVec_pos h fun v hv => Complex.pos_iff.mpr ⟨?_,?_⟩
  · have hv' := hp (‖v‖⁻¹ • v) (mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜 := ℝ) hv))
    have hn : 0 < ‖v‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hv)
    simpa only [star_smul, star_trivial, mulVec_smul, smul_dotProduct, dotProduct_smul,
      Complex.smul_re, smul_eq_mul, mul_pos_iff_of_pos_left hn] using hv'
  · exact (isHermitian_iff_im_dotProduct_mulVec_eq_zero_of_complex.mp h v).symm

namespace ComplexCover.Potential
open scoped Matrix.Norms.Operator
variable [DecidableEq ι] {κ X : Type*} [TopologicalSpace X] [CompactSpace X]
  {a : ComplexCover ι κ X} (b : a.Potential)

/-- The admissible parameters form an open set, even for an infinite atlas. -/
theorem isOpen_positiveFamily (f : A → X → ℝ) (hf : ∀ u, a.Twice (f u))
    (hc : ∀ i u y, y ∈ (a.e i).source →
      ContinuousAt (fun p : A × (ι → ℂ) => a.hessian (f p.1) i p.2) (u,y)) :
    IsOpen {u | ∀ i y, y ∈ (a.e i).source → (b.metric i y + a.hessian (f u) i y).PosDef} := by
  refine isOpen_iff_mem_nhds.mpr fun u hu => ?_
  let P (v : A) (x : X) := ∀ i y, y ∈ (a.e i).source → a.e i y = x →
    (b.metric i y + a.hessian (f v) i y).PosDef
  suffices near : ∀ᶠ v in 𝓝 u, ∀ x ∈ (univ : Set X), P v x from
    near.mono fun _ hv i y hy => hv _ (mem_univ _) i y hy rfl
  apply isCompact_univ.eventually_forall_of_forall_eventually
  intro x _
  obtain ⟨j,hx⟩ := a.covers x
  have hy := (a.e j).map_target hx
  let G (p : A × (ι → ℂ)) := b.metric j p.2 + a.hessian (f p.1) j p.2
  have cb : ContinuousAt (b.metric j) ((a.e j).symm x) :=
    (ComplexHessian.contDiff_gram ComplexCoordinates.X ComplexCoordinates.Y
      (b.smooth_at hy) (m := 0) (by norm_num)).continuousAt
  have cg : ContinuousAt G (u,(a.e j).symm x) :=
    (cb.comp (f := Prod.snd) (x := (u,(a.e j).symm x)) continuousAt_snd).add (hc j u _ hy)
  have herm : ∀ᶠ p in 𝓝 (u,(a.e j).symm x), (G p).IsHermitian := by
    filter_upwards [continuousAt_snd.eventually ((a.e j).open_source.mem_nhds hy)] with p hp
    exact (b.positive j _ hp).isHermitian.add (hessian_hermitian (hf p.1) hp)
  have near := MatrixCalculus.eventually_posDef cg herm (hu j _ hy)
  have coord : ContinuousAt (fun p : A × X => (p.1,(a.e j).symm p.2)) (u,x) :=
    continuousAt_fst.prodMk (((a.e j).symm.continuousAt hx).comp continuousAt_snd)
  filter_upwards [coord.eventually near,
    continuousAt_snd.eventually ((a.e j).open_target.mem_nhds hx)] with p hp hj
  rintro i y hi hxy
  have mem : a.e i y ∈ (a.e j).target := hxy.symm ▸ hj
  rw [b.metric_add_hessian_transition (hf p.1) hi mem]
  apply PosDef.mul_mul_conjTranspose_same _ (vecMul_injective_of_isUnit
    ((ComplexCoordinates.jac (a.tr i j) y).isUnit_iff_isUnit_det.mpr (a.tr_unit hi mem)))
  rw [tr, Function.comp_apply, hxy]
  exact hp

end ComplexCover.Potential
end Kahler
