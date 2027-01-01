import MAKH.Almost
import LogVolumeExcerpt
import Kahler.ModelMetric

/-! # Comparing the two real descriptions of the complex Monge–Ampère equation

Run with `sh scripts/check-ma.sh`. The script imports the upstream chart theory and
extracts only the definition of LogVolume from the pinned solver source. No
existence or uniqueness proof is imported. The final implication has
an explicit solver parameter.
-/

namespace Kahler.Compat
open ComplexCoordinates ComplexHessian Module Filter
open PotentialChart (complexify)
open scoped Topology ComplexOrder

theorem complexHessian_eq_projectedDDc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : E → E →L[ℝ] E) (u : E → ℝ) (x v w : E) :
    MAKH.Chart.complexHessian J u x v w = projectedDDc J u x v w := rfl

section RealChart
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Equality of the two exterior algebra elements is equivalent to matching
their evaluations on ordered pairs, without a choice of basis or orientation. -/
theorem realWedge_eq_exteriorTwo_iff (A : E →L[ℝ] E →L[ℝ] ℝ)
    (hA : ∀ v w, A v w = -A w v) (ω : E [⋀^Fin 2]→L[ℝ] ℝ) :
    MAKH.Intrinsic.realWedge A hA = exteriorTwo ω ↔ ∀ v w, A v w = ω ![v,w] := by
  refine (MAKH.asRealWedge_eq_iff A.toLinearMap₁₂ hA
    (formEquiv ω.toAlternatingMap).property).trans ?_
  refine forall_congr' fun v => forall_congr' fun w => ?_
  rw [MAKH.wedgeEval_pairing]
  change evaluateForm (formEquiv ω.toAlternatingMap) ![v,w] = A v w ↔ _
  rw [evaluateForm_equiv]
  exact eq_comm

/-- Give the upstream alternating map its original continuous pairing. -/
noncomputable def realTwoForm (A : E →L[ℝ] E →L[ℝ] ℝ)
    (hA : ∀ v w, A v w = -A w v) : E [⋀^Fin 2]→L[ℝ] ℝ where
  toAlternatingMap := MAKH.alternatingOfBilinear A.toLinearMap₁₂ hA
  cont := by
    change Continuous fun v : Fin 2 → E => A (v 0) (v 1)
    exact (A.continuous.comp (continuous_apply 0)).clm_apply (continuous_apply 1)

variable {J : E → E →L[ℝ] E} {u : E → ℝ} {x : E}
  {ω η : E →L[ℝ] E →L[ℝ] ℝ}

/-- In a fixed real chart the upstream positivity and volume tests are exactly
the two tests in the local volume equation. No coordinate choice is required. -/
theorem isRealVolumeSolution_iff_makh
    (hω : ∀ v w, ω v w = -ω w v) (hη : ∀ v w, η v w = -η w v)
    (pert : ∀ v w, η v w = ω v w + MAKH.Chart.complexHessian J u x v w)
    (n : ℕ) (r : ℝ) :
    IsRealVolumeSolution n J u x (realTwoForm ω hω) r ↔
      (∀ v, v ≠ 0 → 0 < η v (J x v)) ∧
      MAKH.Intrinsic.realWedge η hη ^ n =
        Real.exp r • MAKH.Intrinsic.realWedge ω hω ^ n := by
  have base := (realWedge_eq_exteriorTwo_iff ω hω (realTwoForm ω hω)).mpr (fun _ _ => rfl)
  rw [base]
  constructor
  · rintro ⟨Ω, eq, pos, vol⟩
    have pair (v w : E) : η v w = Ω ![v,w] := (pert v w).trans (eq v w).symm
    rw [(realWedge_eq_exteriorTwo_iff η hη Ω).mpr pair]
    exact ⟨fun v hv => by rw [pair]; exact pos v hv, vol⟩
  · rintro ⟨pos, vol⟩
    rw [(realWedge_eq_exteriorTwo_iff η hη (realTwoForm η hη)).mpr (fun _ _ => rfl)] at vol
    exact ⟨realTwoForm η hη, pert, pos, vol⟩

/-- Convert the real tests into the complex determinant equation on a chart
with a possibly different real coordinate norm. -/
theorem realWedge_iff_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : E ≃L[ℝ] (ι → ℂ)) {A : Matrix ι ι ℂ} (hA : A.PosDef) {f : (ι → ℂ) → ℝ}
    (hJ : ∀ᶠ y in 𝓝 x, ∀ v, e (J y v) = Complex.I • e v)
    (hu : u =ᶠ[𝓝 x] f ∘ e) (hf : ContDiffAt ℝ 2 f (e x))
    (hω : ∀ v w, ω v w = -ω w v) (hη : ∀ v w, η v w = -η w v)
    (back : ∀ v w, ω v w = fundamental A ![e v, e w])
    (pert : ∀ v w, η v w = ω v w + MAKH.Chart.complexHessian J u x v w)
    (r : ℝ) :
    (∀ v, v ≠ 0 → 0 < η v (J x v)) ∧
        MAKH.Intrinsic.realWedge η hη ^ Fintype.card ι =
          Real.exp r • MAKH.Intrinsic.realWedge ω hω ^ Fintype.card ι ↔
      (A + gram X Y (complexify f) (e x)).PosDef ∧
        (A + gram X Y (complexify f) (e x)).det = (Real.exp r : ℂ) * A.det :=
  (isRealVolumeSolution_iff_makh hω hη pert _ r).symm.trans
    (isRealVolumeSolution_iff e hJ hu hf (ω := realTwoForm ω hω) back hA r)

end RealChart

open Bundle MAKH.AH MAKH.Intrinsic
open scoped Manifold ContDiff

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {J : EndField E M} {ωg : TwoField E M}

/-- The smoothness, positivity and real volume clauses of the upstream
definition are exactly the chart conditions, at the same potential. -/
theorem logVolume_iff (n : ℕ) (hw : IsPositiveForm J ωg) (v R : M → ℝ) :
    MAKH.AB.Auxiliary.LogVolume n hw v R ↔
      ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ v ∧
      ∀ p, IsRealVolumeSolution n (inFrame J p) (v ∘ (chartAt E p).symm) (chartAt E p p)
        (realTwoForm (atCenter ωg p) (center_skew hw p)) (R p) := by
  unfold MAKH.AB.Auxiliary.LogVolume
  refine and_congr Iff.rfl ?_
  rw [← forall_and]
  exact forall_congr' fun p => (isRealVolumeSolution_iff_makh (center_skew hw p)
    (potentialForm_skew v (inFrame J) (atCenter ωg) p (center_skew hw p))
    (potentialForm_apply v (inFrame J) (atCenter ωg) p) n (R p)).symm

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] {a : ComplexCover ι κ M}
  {G : a.Form} (r : a.RealFrame E) (hG : G.IsKahler) (hw : IsPositiveForm J ωg)
  (hJ : ∀ p, ∀ᶠ y in 𝓝 (chartAt E p p), ∀ X,
    r.coord p (inFrame J p y X) = Complex.I • r.coord p X)
  (hΩ : ∀ p X Y, atCenter ωg p X Y =
    ComplexCoordinates.fundamental (G.coeff (a.index p) (a.point p))
      ![r.coord p X, r.coord p Y])

include hG hJ hΩ

/-- Equality of the global equations for the same function, including
manifold smoothness in the two model norms. -/
theorem logVolume_iff_realVolume (φ R : M → ℝ) :
    MAKH.AB.Auxiliary.LogVolume (Fintype.card ι) hw φ R ↔ G.RealVolume φ R :=
  (logVolume_iff _ hw φ R).trans
    (r.volume_iff hG (Ω := fun p => realTwoForm (atCenter ωg p) (center_skew hw p))
      hJ hΩ φ R)

/-- Transport output in the signature of the auxiliary positive-slope
solver, preserving the forcing and forgetting uniqueness. -/
theorem positiveSlopeVolume_of_logVolume
    (solve : ∀ F : M → ℝ, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ F → ∀ s : ℝ, 0 < s →
      ∃! v, MAKH.AB.Auxiliary.LogVolume (Fintype.card ι) hw v (fun p => F p + s * v p)) :
    G.PositiveSlopeVolume := by
  let := a.realAtlas
  intro _ _ _ _ _ _ F hF s hs
  obtain ⟨v,eq,_⟩ := solve F ((r.smooth_iff F).mpr hF) s hs
  exact ⟨v, (logVolume_iff_realVolume r hG hw hJ hΩ _ _).mp eq⟩

end Kahler.Compat

namespace Kahler.Compat
open Bundle MAKH.AH ComplexCoordinates Filter
open scoped Manifold ContDiff Topology ComplexOrder Matrix.Norms.Operator

section Model
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] {ι κ : Type*} [Fintype ι] [DecidableEq ι]
  (a : ComplexCover ι κ M) (e : E ≃L[ℝ] (ι → ℂ))

omit [DecidableEq ι] in
theorem model_complex :
    let := a.modelAtlas e
    IsComplexField (a.modelJ e) := by
  let := a.modelAtlas e
  refine ⟨fun p => ?_, a.modelJ_sq e⟩
  refine contDiffOn_clm_apply.mpr fun X => ?_
  exact (contDiffOn_const (c := e.symm (Complex.I • e X))).congr fun _ hy =>
    a.modelJ_chart e p hy X

variable {a} {G : a.Form}

set_option synthInstance.maxHeartbeats 100000 in
theorem model_positive (hG : G.IsKahler) :
    letI := a.modelAtlas e
    ∀ [RiemannianBundle (fun p : M ↦ TangentSpace 𝓘(ℝ,E) p)],
    IsPositiveForm (a.modelJ e) (G.modelOmega e) := by
  let := a.modelAtlas e
  intro _
  refine ⟨fun p => ?_, G.modelOmega_skew e, G.modelOmega_invariant e, hG.modelOmega_pos e⟩
  refine contDiffOn_clm_apply.mpr fun X => contDiffOn_clm_apply.mpr fun Y => ?_
  have h : ContDiff ℝ ∞ (MatrixCalculus.realMetricForm (ι := ι)) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Matrix ι ι ℂ)
      (F := (ι → ℂ) →L[ℝ] (ι → ℂ) →L[ℝ] ℝ) MatrixCalculus.realMetricFormCLM
  have reg := h.comp_contDiffOn (hG.smooth (a.index p))
  have sm := reg.comp e.contDiff.contDiffOn
    (show Set.MapsTo e (extChartAt 𝓘(ℝ,E) p).target (a.e (a.index p)).source from fun _ hy => hy.2)
  refine ((sm.clm_apply (contDiffOn_const (c := Complex.I • e X))).clm_apply
    (contDiffOn_const (c := e Y))).congr fun _ hy => ?_
  exact (G.modelOmega_chart e p hy X Y).trans (fundamental_metric (G.herm _ _ hy.2) _ _)

/-- The transported tensors on this cover supply both frame identities.
Only solvability on that particular Riemannian background remains. -/
theorem model_volume (hG : G.IsKahler) :
    letI := a.modelAtlas e
    letI := hG.modelTangentMetric e
    let hw := model_positive e hG
    (∀ F : M → ℝ, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ F → ∀ s : ℝ, 0 < s →
      ∃! v, MAKH.AB.Auxiliary.LogVolume (Fintype.card ι) hw v (fun p => F p + s * v p)) →
      G.PositiveSlopeVolume := by
  let := a.modelAtlas e
  let := hG.modelTangentMetric e
  intro hw
  refine positiveSlopeVolume_of_logVolume (a.modelFrame e) hG hw ?_ ?_
  · intro p
    filter_upwards [extChartAt_target_mem_nhds (I := 𝓘(ℝ,E)) p] with y hy
    intro v
    exact (congrArg e (a.modelJ_chart e p hy v)).trans (e.apply_symm_apply _)
  · intro p v w
    have h := G.modelOmega_chart e p (mem_extChartAt_target (I := 𝓘(ℝ,E)) p) v w
    change _ = fundamental (G.coeff (a.index p) (e (e.symm (a.point p)))) ![e v,e w] at h
    rw [e.apply_symm_apply] at h
    exact h

end Model

/-- Parameter form of the smooth positive-slope theorem. The metric is
universally quantified since the penalty problems change the background. -/
def AuxiliarySolver (n : ℕ) (E : Type) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (M : Type*) : Prop :=
  ∀ [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [RiemannianBundle (fun p : M ↦ TangentSpace 𝓘(ℝ,E) p)]
    [CompactSpace M] [ConnectedSpace M]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun p : M ↦ TangentSpace 𝓘(ℝ,E) p)]
    [IsRiemannianManifold 𝓘(ℝ,E) M]
    (J : EndField E M) (Ω : TwoField E M),
    Module.finrank ℝ E = 2 * n → 0 < n → IsComplexField J →
    ∀ hw : IsPositiveForm J Ω,
      (∀ p X Y, Ω p X (J p Y) = inner ℝ X Y) →
      ∀ (s : ℝ), 0 < s → ∀ F : M → ℝ, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ F →
        ∃! v, MAKH.AB.Auxiliary.LogVolume n hw v (fun p => F p + s * v p)

/-- All geometric input to the solver is constructed on the given
background. No identification of frames is left to the caller. -/
theorem yauEquation_of_solver {n : ℕ} {κ M : Type*} [TopologicalSpace M]
    {a : ComplexCover (Fin n) κ M} (G : a.Form)
    (solve : AuxiliarySolver n (EuclideanSpace ℂ (Fin n)) M) :
    G.YauEquation := by
  let := a.realAtlas
  intro c t d cm hn hG F hf k hk
  let E := EuclideanSpace ℂ (Fin n)
  let e : E ≃L[ℝ] (Fin n → ℂ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℂ)
  let := hG.modelMetricSpace e
  let := a.modelAtlas e
  let := a.modelAtlas_smooth e
  let := hG.modelTangentMetric e
  let := hG.modelTangentMetric_smooth e
  let := hG.modelMetric_riemannian e
  have dim : Module.finrank ℝ E = 2 * n := by
    rw [← Module.finrank_mul_finrank ℝ ℂ E, Complex.finrank_real_complex]
    simp [E]
  have pos : 0 < n := by simpa using hn
  have vol : G.PositiveSlopeVolume := model_volume e hG fun f sm s hs => by
    rw [Fintype.card_fin]
    exact solve (a.modelJ e) (G.modelOmega e) dim pos (model_complex a e)
      (model_positive e hG) (hG.modelOmega_inner e) s hs f sm
  exact ComplexCover.Form.positiveSlopeVolume_iff_yauEquation.mp vol c t d cm hn hG F hf k hk

end Kahler.Compat


#print axioms Kahler.Compat.complexHessian_eq_projectedDDc
#print axioms Kahler.Compat.realWedge_eq_exteriorTwo_iff
#print axioms Kahler.Compat.isRealVolumeSolution_iff_makh
#print axioms Kahler.Compat.realWedge_iff_det
#print axioms Kahler.Compat.logVolume_iff
#print axioms Kahler.Compat.logVolume_iff_realVolume
#print axioms Kahler.Compat.positiveSlopeVolume_of_logVolume
#print axioms Kahler.Compat.model_volume
#print axioms Kahler.Compat.yauEquation_of_solver
