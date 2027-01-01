module

public import Kahler.MongeAmpere.PositiveSlopeVolume
import Kahler.TranslationSmooth

/-! # Reading the global volume equation in a different real model

The real charts may use a Euclidean norm even when the complex coordinate
space uses the sup norm. No regularity of the choice of chart is required.
-/
@[expose] public section
namespace Kahler.ComplexCover
open ComplexCoordinates Filter
open scoped Manifold ContDiff Topology ComplexOrder

variable {ι κ M E : Type*} [Fintype ι] [TopologicalSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {a : ComplexCover ι κ M}

/-- Frame identifications are independent of the potential and forcing. -/
structure RealFrame (a : ComplexCover ι κ M) (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ChartedSpace E M] where
  coord : M → E ≃L[ℝ] (ι → ℂ)
  center : ∀ p, coord p (chartAt E p p) = a.point p
  germ : ∀ p, (chartAt E p).symm =ᶠ[𝓝 (chartAt E p p)] (a.e (a.index p)) ∘ coord p

namespace RealFrame
variable [ChartedSpace E M] (r : RealFrame a E)
include r

theorem smooth_iff (φ : M → ℝ) :
    letI := a.realAtlas
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ φ ↔ ContMDiff 𝓘(ℝ,ι → ℂ) 𝓘(ℝ) ∞ φ := by
  let := a.realAtlas
  apply forall_congr'
  intro p
  rw [contMDiffAt_iff, contMDiffAt_iff, (𝓘(ℝ,E)).range_eq_univ,
    (𝓘(ℝ,ι → ℂ)).range_eq_univ, contDiffWithinAt_univ, contDiffWithinAt_univ]
  refine and_congr_right fun _ => ?_
  change ContDiffAt ℝ ∞ (φ ∘ (chartAt E p).symm) (chartAt E p p) ↔
    ContDiffAt ℝ ∞ (φ ∘ a.e (a.index p)) (a.point p)
  rw [← r.center p]
  have eq := (r.germ p).fun_comp φ
  constructor
  · intro h
    have t := h.congr_of_eventuallyEq eq.symm
    have u : ContDiffAt ℝ ∞ (r.coord p).symm (r.coord p (chartAt E p p)) :=
      (r.coord p).symm.contDiff.contDiffAt
    have hh := ContDiffAt.comp _ (g := φ ∘ (a.e (a.index p) ∘ r.coord p))
      (by rw [ContinuousLinearEquiv.symm_apply_apply]; exact t) u
    simpa only [Function.comp_def, ContinuousLinearEquiv.apply_symm_apply] using hh
  · intro h
    exact (h.comp _ (r.coord p).contDiff.contDiffAt).congr_of_eventuallyEq eq

variable [DecidableEq ι] [FiniteDimensional ℝ E]

/-- Test positivity and the volume equation in the chosen real frames.
The background only has to match at each center. -/
theorem volume_iff {G : a.Form} (hG : G.IsKahler)
    {J : M → E → E →L[ℝ] E} {Ω : M → E [⋀^Fin 2]→L[ℝ] ℝ}
    (hJ : ∀ p, ∀ᶠ y in 𝓝 (chartAt E p p), ∀ v, r.coord p (J p y v) = Complex.I • r.coord p v)
    (hΩ : ∀ p v w, Ω p ![v,w] =
      fundamental (G.coeff (a.index p) (a.point p)) ![r.coord p v,r.coord p w])
    (φ R : M → ℝ) :
    (ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ φ ∧ ∀ p, IsRealVolumeSolution (Fintype.card ι)
      (J p) (φ ∘ (chartAt E p).symm) (chartAt E p p) (Ω p) (R p)) ↔ G.RealVolume φ R := by
  let := a.realAtlas
  rw [r.smooth_iff, Form.realVolume_iff hG]
  apply and_congr_right
  intro sm
  have smooth : a.SmoothScalar φ :=
    fun i => contMDiffOn_iff_contDiffOn.mp (sm.comp_contMDiffOn (a.contMDiffOn_param_smooth i))
  refine Iff.trans ?_ (Form.positive_ratio_iff G (G.addHessian smooth) R)
  apply forall_congr'
  intro p
  have hf : ContDiffAt ℝ 2 (φ ∘ a.e (a.index p)) (r.coord p (chartAt E p p)) := by
    rw [r.center]
    exact ((smooth _).contDiffAt ((a.e _).open_source.mem_nhds (a.point_mem p))).of_le (by simp)
  rw [isRealVolumeSolution_iff (r.coord p) (hJ p) ((r.germ p).fun_comp φ) hf (hΩ p)
    (hG.positive _ _ (a.point_mem p)), r.center]
  rfl

end RealFrame

section ChangeModel
variable (a : ComplexCover ι κ M) (e : E ≃L[ℝ] (ι → ℂ))

/-- Transport the chosen complex parametrizations to a real model. -/
@[instance_reducible] noncomputable def modelAtlas : ChartedSpace E M where
  atlas := Set.range fun i => (e.toHomeomorph.transOpenPartialHomeomorph (a.e i)).symm
  chartAt p := (e.toHomeomorph.transOpenPartialHomeomorph (a.e (a.index p))).symm
  mem_chart_source := a.mem
  chart_mem_atlas p := ⟨a.index p, rfl⟩

noncomputable def modelFrame :
    letI := a.modelAtlas e
    RealFrame a E :=
  letI := a.modelAtlas e
  { coord := fun _ => e
    center := fun p => e.apply_symm_apply (a.point p)
    germ := fun _ => EventuallyEq.rfl }

theorem modelAtlas_smooth :
    letI := a.modelAtlas e
    IsManifold 𝓘(ℝ,E) ∞ M := by
  let := a.modelAtlas e
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩ y hy
  have ht : ContDiffAt ℝ ∞ (a.tr i j) (e y) := tr_smooth hy.1.1 hy.1.2
  exact ((e.symm.contDiff.contDiffAt).comp y (ht.comp y e.contDiff.contDiffAt)).contDiffWithinAt

end ChangeModel
end Kahler.ComplexCover
