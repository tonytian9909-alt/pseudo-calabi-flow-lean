module

public import Kahler.MongeAmpere.RealVolumeFrame
public import Kahler.QuadraticBound
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Kahler.Dbar.DbarVectorChange
import Kahler.InducedRegularity
import Mathlib.Geometry.Manifold.VectorBundle.Hom

/-! # A Hermitian metric in arbitrary real model coordinates

The preferred chart defines the tensors in each tangent space. Differentiating
the inverse chart shows that the tensors have the prescribed coefficients
throughout every chart, even where the preferred chart changes.
-/

@[expose] public section
noncomputable section
namespace Kahler.ComplexCover
open Bundle Manifold Matrix MatrixCalculus ComplexCoordinates Filter
open scoped Manifold ContDiff ComplexOrder Topology Matrix.Norms.Operator

variable {ι κ M E : Type*} [Fintype ι] [TopologicalSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "I₀" => 𝓘(ℝ,E)
local notation "W" => (ι → ℂ)

section Coordinates
variable (a : ComplexCover ι κ M) (e : E ≃L[ℝ] (ι → ℂ))

def modelCoord (p : M) :
    letI := a.modelAtlas e
    TangentSpace I₀ p ≃L[ℝ] W :=
  letI := a.modelAtlas e
  (tangentSpaceCastModel I₀ p).trans e

def modelJ (p : M) :
    letI := a.modelAtlas e
    TangentSpace I₀ p →L[ℝ] TangentSpace I₀ p :=
  letI := a.modelAtlas e
  (a.modelCoord e p).symm.toContinuousLinearMap.comp
    (Complex.I • (a.modelCoord e p).toContinuousLinearMap)

theorem modelJ_coord (p : M) :
    letI := a.modelAtlas e
    ∀ v, a.modelCoord e p (a.modelJ e p v) = Complex.I • a.modelCoord e p v := by
  let := a.modelAtlas e
  intro v
  exact (a.modelCoord e p).apply_symm_apply _

theorem modelJ_sq (p : M) :
    letI := a.modelAtlas e
    ∀ v, a.modelJ e p (a.modelJ e p v) = -v := by
  let := a.modelAtlas e
  intro v
  apply (a.modelCoord e p).injective
  rw [modelJ_coord, modelJ_coord, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg]

/-- Differential of the inverse chart on the real model. -/
def modelPush (p : M) (y : E) :
    letI := a.modelAtlas e
    E →L[ℝ] TangentSpace I₀ ((extChartAt I₀ p).symm y) :=
  letI := a.modelAtlas e
  mfderiv I₀ I₀ (extChartAt I₀ p).symm y

theorem modelPush_coord (p : M) {y : E} :
    letI := a.modelAtlas e
    y ∈ (extChartAt I₀ p).target → ∀ v,
      a.modelCoord e ((extChartAt I₀ p).symm y) (a.modelPush e p y v) =
        fderiv ℂ (a.tr (a.index p) (a.index ((extChartAt I₀ p).symm y))) (e y) (e v) := by
  let := a.modelAtlas e
  let := a.modelAtlas_smooth e
  intro hy v
  let q := (extChartAt I₀ p).symm y
  let t := a.tr (a.index p) (a.index q)
  have h : DifferentiableAt ℂ t (e y) :=
    (a.transition (a.index p) (a.index q) (e y) hy.2 (a.mem q)).differentiableAt (by simp)
  have md : MDifferentiableAt I₀ I₀ (extChartAt I₀ p).symm y :=
    (mdifferentiableWithinAt_extChartAt_symm hy).mdifferentiableAt (by simp [mfld_simps])
  have chain := e.symm.hasFDerivAt.comp y
    ((h.restrictScalars ℝ).hasFDerivAt.comp y e.hasFDerivAt)
  rw [modelPush, mfderiv, ite_eq_left md, (I₀).range_eq_univ, fderivWithin_univ]
  change e (fderiv ℝ (e.symm ∘ t ∘ e) y v) = _
  rw [chain.fderiv, h.fderiv_restrictScalars ℝ]
  exact e.apply_symm_apply _

theorem modelJ_chart (p : M) {y : E} :
    letI := a.modelAtlas e
    y ∈ (extChartAt I₀ p).target → ∀ v,
      (a.modelPush e p y).inverse
        (a.modelJ e ((extChartAt I₀ p).symm y) (a.modelPush e p y v)) =
          e.symm (Complex.I • e v) := by
  let := a.modelAtlas e
  let := a.modelAtlas_smooth e
  intro hy v
  have inv := isInvertible_mfderivWithin_extChartAt_symm hy
  rw [(I₀).range_eq_univ, mfderivWithin_univ] at inv
  have hi : (a.modelPush e p y).IsInvertible := inv
  apply hi.inverse_apply_eq.mpr
  apply (a.modelCoord e _).injective
  rw [modelJ_coord, modelPush_coord a e p hy, modelPush_coord a e p hy,
    e.apply_symm_apply, map_smul]

end Coordinates

namespace Form
variable [DecidableEq ι] {a : ComplexCover ι κ M}
section TwoForm
variable (G : a.Form) (e : E ≃L[ℝ] (ι → ℂ))

def modelOmega (p : M) :
    letI := a.modelAtlas e
    TangentSpace I₀ p →L[ℝ] TangentSpace I₀ p →L[ℝ] ℝ :=
  letI := a.modelAtlas e
  let c := e.toContinuousLinearMap
  let Ω : E →L[ℝ] E →L[ℝ] ℝ :=
    (realMetricForm (G.coeff (a.index p) (a.point p))).bilinearComp (Complex.I • c) c
  Ω

theorem modelOmega_coord (p : M) :
    letI := a.modelAtlas e
    ∀ v w, G.modelOmega e p v w =
      fundamental (G.coeff (a.index p) (a.point p)) ![a.modelCoord e p v, a.modelCoord e p w] := by
  let := a.modelAtlas e
  intro v w
  exact (fundamental_metric (G.herm _ _ (a.point_mem p)) _ _).symm

theorem modelOmega_skew (p : M) :
    letI := a.modelAtlas e
    ∀ v w, G.modelOmega e p v w = -G.modelOmega e p w v := by
  let := a.modelAtlas e
  intro v w
  rw [modelOmega_coord, modelOmega_coord, fundamental_eval, fundamental_eval]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem modelOmega_invariant (p : M) :
    letI := a.modelAtlas e
    ∀ v w, G.modelOmega e p (a.modelJ e p v) (a.modelJ e p w) = G.modelOmega e p v w := by
  let := a.modelAtlas e
  intro v w
  rw [modelOmega_coord, modelOmega_coord, modelJ_coord, modelJ_coord,
    fundamental_J_invariant (G.herm _ _ (a.point_mem p))]

theorem modelOmega_chart (p : M) {y : E} :
    letI := a.modelAtlas e
    y ∈ (extChartAt I₀ p).target → ∀ v w,
      G.modelOmega e ((extChartAt I₀ p).symm y) (a.modelPush e p y v) (a.modelPush e p y w) =
        fundamental (G.coeff (a.index p) (e y)) ![e v,e w] := by
  let := a.modelAtlas e
  intro hy v w
  let q := (extChartAt I₀ p).symm y
  have hi : e y ∈ (a.e (a.index p)).source := hy.2
  have hj : a.e (a.index p) (e y) ∈ (a.e (a.index q)).target := a.mem q
  have hd : DifferentiableAt ℂ (a.tr (a.index p) (a.index q)) (e y) :=
    (a.transition _ _ _ hi hj).differentiableAt (by simp)
  rw [modelOmega_coord, a.modelPush_coord e p hy, a.modelPush_coord e p hy,
    fundamental_apply_dot (G.herm _ _ (a.point_mem q)), fundamental_apply_dot (G.herm _ _ hi),
    fderiv_vecMul hd, fderiv_vecMul hd, G.change hi hj, star_vecMul,
    ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec (e v)]
  rfl

end TwoForm

namespace IsKahler
variable {G : a.Form} (h : G.IsKahler) (e : E ≃L[ℝ] (ι → ℂ))

include h in
theorem modelOmega_pos (p : M) :
    letI := a.modelAtlas e
    ∀ v, v ≠ 0 → 0 < G.modelOmega e p v (a.modelJ e p v) := by
  let := a.modelAtlas e
  intro v hv
  rw [modelOmega_coord, modelJ_coord, fundamental_J_right (G.herm _ _ (a.point_mem p))]
  exact realMetricForm_pos (h.positive _ _ (a.point_mem p)) _
    ((map_ne_zero_iff _ (a.modelCoord e p).injective).mpr hv)

variable [FiniteDimensional ℝ E]

/-- Pull the real inner product back along the preferred chart. Its norm
induces the existing tangent topology. -/
@[instance_reducible]
def modelTangentMetric :
    letI := a.modelAtlas e
    RiemannianBundle (fun p : M => TangentSpace I₀ p) := by
  letI := a.modelAtlas e
  let B (p : M) : E →L[ℝ] E →L[ℝ] ℝ :=
    (realMetricForm (G.coeff (a.index p) (a.point p))).bilinearComp
      e.toContinuousLinearMap e.toContinuousLinearMap
  have pos (p : M) (v : E) (hv : v ≠ 0) : 0 < B p v v :=
    realMetricForm_pos (h.positive _ _ (a.point_mem p)) (e v) ((map_ne_zero_iff _ e.injective).mpr hv)
  refine ⟨⟨B, ?_, pos, ?_, ?_⟩⟩
  · exact fun p v w => realMetricForm_symm (G.herm _ _ (a.point_mem p)) (e v) (e w)
  · exact fun p => ((B p).continuous.clm_apply continuous_id).continuousAt
  · exact fun p => isVonNBounded_of_positive_form (B p) (pos p)

theorem modelOmega_inner (p : M) :
    letI := a.modelAtlas e
    letI := h.modelTangentMetric e
    ∀ v w, G.modelOmega e p v (a.modelJ e p w) = inner ℝ v w := by
  let := a.modelAtlas e
  let := h.modelTangentMetric e
  intro v w
  rw [modelOmega_coord, modelJ_coord, fundamental_J_right (G.herm _ _ (a.point_mem p))]
  rfl

theorem modelMetric_chart (p : M) {y : E} :
    letI := a.modelAtlas e
    letI := h.modelTangentMetric e
    y ∈ (extChartAt I₀ p).target → ∀ v w,
      inner ℝ (a.modelPush e p y v) (a.modelPush e p y w) =
        realMetricForm (G.coeff (a.index p) (e y)) (e v) (e w) := by
  let := a.modelAtlas e
  let := a.modelAtlas_smooth e
  let := h.modelTangentMetric e
  intro hy v w
  have inv := isInvertible_mfderivWithin_extChartAt_symm hy
  rw [(I₀).range_eq_univ, mfderivWithin_univ] at inv
  have hi : (a.modelPush e p y).IsInvertible := inv
  rw [← h.modelOmega_inner e, hi.inverse_apply_eq.mp (a.modelJ_chart e p hy w),
    G.modelOmega_chart e p hy, e.apply_symm_apply,
    fundamental_J_right (G.herm (a.index p) (e y) hy.2)]

private theorem modelMetric_inCoordinates (p q : M) :
    letI := a.modelAtlas e
    letI := a.modelAtlas_smooth e
    letI := h.modelTangentMetric e
    q ∈ (chartAt E p).source → ∀ v w,
      ContinuousLinearMap.inCoordinates E (TangentSpace I₀) (E →L[ℝ] ℝ)
        (fun t : M => TangentSpace I₀ t →L[ℝ] ℝ) p q p q ((h.modelTangentMetric e).g.inner q) v w =
        realMetricForm (G.coeff (a.index p) (e (extChartAt I₀ p q))) (e v) (e w) := by
  let := a.modelAtlas e
  let := a.modelAtlas_smooth e
  let := h.modelTangentMetric e
  intro hq v w
  have mem : q ∈ (trivializationAt E (TangentSpace I₀) p).baseSet := hq
  rw [inCoordinates_apply_eq₂ (E₃ := Trivial M ℝ) mem mem (Set.mem_univ _)]
  simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
    LinearMap.id_apply]
  rw [← Trivialization.symmL_apply (R := ℝ) _ mem, ← Trivialization.symmL_apply (R := ℝ) _ mem,
    TangentBundle.symmL_trivializationAt hq, (I₀).range_eq_univ, mfderivWithin_univ]
  let L (z : E) : E →L[ℝ] E := a.modelPush e p z
  let B (t : M) : E →L[ℝ] E →L[ℝ] ℝ := (h.modelTangentMetric e).g.inner t
  let z := extChartAt I₀ p q
  have src : q ∈ (extChartAt I₀ p).source := by simpa using hq
  have eq := h.modelMetric_chart e p ((extChartAt I₀ p).map_source src) v w
  change B ((extChartAt I₀ p).symm z) (L z v) (L z w) = _ at eq
  change B q (L z v) (L z w) = _
  have round : (extChartAt I₀ p).symm z = q := (extChartAt I₀ p).left_inv src
  rwa [round] at eq

/-- Only the coefficients of the fixed chart enter the local smoothness proof. -/
theorem modelTangentMetric_smooth :
    letI := a.modelAtlas e
    letI := a.modelAtlas_smooth e
    letI := h.modelTangentMetric e
    IsContMDiffRiemannianBundle I₀ ∞ E (fun p : M => TangentSpace I₀ p) := by
  let := a.modelAtlas e
  let := a.modelAtlas_smooth e
  let := h.modelTangentMetric e
  refine ⟨(h.modelTangentMetric e).g.inner, ?_, fun _ _ _ => rfl⟩
  intro p
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, contMDiffAt_clm_apply_iff.mpr fun v =>
    contMDiffAt_clm_apply_iff.mpr fun w => ?_⟩
  have hz : e (extChartAt I₀ p p) ∈ (a.e (a.index p)).source :=
    (mem_extChartAt_target (I := I₀) p).2
  have smooth : ContDiffAt ℝ ∞ (fun z : E => realMetricForm
      (G.coeff (a.index p) (e z)) (e v) (e w)) (extChartAt I₀ p p) := by
    have hc := ((h.smooth (a.index p)).contDiffAt ((a.e _).open_source.mem_nhds hz)).comp
      (extChartAt I₀ p p) e.contDiff.contDiffAt
    exact (((realMetricFormCLM.contDiff.contDiffAt.comp _ hc).clm_apply
      (contDiffAt_const (c := e v))).clm_apply (contDiffAt_const (c := e w)))
  refine ((contMDiffAt_iff_contDiffAt.mpr smooth).comp (f := extChartAt I₀ p) p
    contMDiffAt_extChartAt).congr_of_eventuallyEq ?_
  filter_upwards [(chartAt E p).open_source.mem_nhds (mem_chart_source E p)] with q hq
  exact h.modelMetric_inCoordinates e p q hq v w

theorem modelTangentMetric_continuous :
    letI := a.modelAtlas e
    letI := a.modelAtlas_smooth e
    letI := h.modelTangentMetric e
    IsContinuousRiemannianBundle E (fun p : M => TangentSpace I₀ p) := by
  let := a.modelAtlas e
  let := a.modelAtlas_smooth e
  let := h.modelTangentMetric e
  obtain ⟨g, reg, eq⟩ := (h.modelTangentMetric_smooth e).exists_contMDiff
  exact ⟨g, reg.continuous, eq⟩

variable [T3Space M] [PreconnectedSpace M]

/-- The Riemannian length distance, retaining the original topology on the base.
Connectedness ensures that this distance is finite. -/
@[instance_reducible]
def modelMetricSpace : MetricSpace M := by
  letI := a.modelAtlas e
  letI := a.modelAtlas_smooth e
  letI := h.modelTangentMetric e
  letI := h.modelTangentMetric_continuous e
  letI : EMetricSpace M := EMetricSpace.ofRiemannianMetric I₀ M
  exact EMetricSpace.toMetricSpace fun x y => by
    rw [edist_comm, ← lt_top_iff_ne_top, ← Metric.mem_eball]
    exact isPreconnected_univ.subset_isClopen Metric.isClopen_eball_top
      ⟨x, Set.mem_univ x, by simp⟩ (Set.mem_univ y)

theorem modelMetric_riemannian :
    letI := h.modelMetricSpace e
    letI := a.modelAtlas e
    letI := a.modelAtlas_smooth e
    letI := h.modelTangentMetric e
    IsRiemannianManifold I₀ M := by
  let := h.modelMetricSpace e
  let := a.modelAtlas e
  let := a.modelAtlas_smooth e
  let := h.modelTangentMetric e
  exact ⟨fun _ _ => rfl⟩

end IsKahler

end Form
end Kahler.ComplexCover
