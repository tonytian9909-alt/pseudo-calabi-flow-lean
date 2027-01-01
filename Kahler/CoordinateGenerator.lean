module

public import Kahler.ChartGradient
public import Kahler.TranslationVelocity
public import Kahler.OperatorExtension
public import Kahler.HolderSpaces.LittleSmooth

/-! # Infinitesimal action in little Hölder coordinates

The transported velocity acts on the differential of the current strong
coordinate. Only this velocity depends on the parameter in the operator
itself. Integration after evaluation recovers the weak derivative without
differentiating the pullback in the strong norm.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Coordinates
open Little Metric Set ContinuousLinearMap
open scoped ContDiff

variable {I κ X E F : Type*} [Fintype I] [Fintype κ] [MetricSpace X] [CompactSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {a : ComplexCover I κ X} {ι : E →L[ℝ] F} {r : Realization X F}
local notation "W" => (I → ℂ)
variable (c : Coordinates a ι r) {i : κ} {y : I → ℂ}
  (t : ChartTranslation (a.e i) y) (lip : ChartBiLip (a.e i))

/-- A smooth coefficient gives a smooth family of bounded operators
after fixed input and output maps. -/
private theorem smooth_composition {P U Z V : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T : U →L[ℝ] Z →L[ℝ] V) (pre : E →L[ℝ] Z) (post : V →L[ℝ] F)
    {v : P → U} (h : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (fun p => post.comp ((T (v p)).comp pre)) :=
  (contDiff_const (c := post)).clm_comp
    ((T.contDiff.comp h).clm_comp (contDiff_const (c := pre)))

include c lip in
theorem generator :
    ∃ G : W → E →L[ℝ] W →L[ℝ] F, ContDiff ℝ ∞ G ∧
      (∀ b v z, z ∈ t.K → (r.ev (a.e i z)).comp (G b v) =
        (fderiv ℝ (fun w => r.ev (a.e i w) (ι v)) z).comp (t.velocity b z)) ∧
      (∀ b v x, x ∉ a.e i '' t.K → (r.ev x).comp (G b v) = 0) := by
  obtain ⟨δ,hδ,src⟩ := t.compact.exists_cthickening_subset_open (a.e i).open_source t.sub
  let D := cthickening δ t.K
  let : CompactSpace ↥D := isCompact_iff_compactSpace.mp t.compact.cthickening
  have sub : t.K ⊆ interior D := (self_subset_thickening hδ t.K).trans
    (thickening_subset_interior_cthickening _ _)
  obtain ⟨grad,d⟩ := c.gradient (i := i) (D := D) src
  obtain ⟨V,hV,val⟩ := exists_smooth_supported (D := D) (K := t.K) (f := t.velocity)
    r.pos r.lt t.smooth_velocity (fun p _ h => t.velocity_zero p h)
  let L := (compL ℝ W W ℝ).flip
  let T := supportedPair (β := r.β) (D := D) (K := t.K) L
  obtain ⟨post,onD,offK⟩ := r.operatorExtension (P := W) lip t.compact sub src
  let G : W → E →L[ℝ] W →L[ℝ] F := fun b => post.comp ((T (V b)).comp grad)
  have reg : ContDiff ℝ ∞ G :=
    smooth_composition (U := ↥(supported r.β D t.K (W →L[ℝ] W)))
      (Z := Space r.β ↥D (W →L[ℝ] ℝ)) (V := ↥(supported r.β D t.K (W →L[ℝ] ℝ)))
      T grad post hV
  refine ⟨G,reg,?_,fun b v x hx => offK (T (V b) (grad v)) x hx⟩
  intro b v z hz
  let q : D := ⟨z,interior_subset (sub hz)⟩
  refine (onD (T (V b) (grad v)) q).trans ?_
  change (Little.ev q (grad v)).comp (supportedEval q (V b)) = _
  rw [val, d]

def drift : W → E →L[ℝ] W →L[ℝ] F :=
  (c.generator t lip).choose

theorem smooth_drift : ContDiff ℝ ∞ (c.drift t lip) :=
  (c.generator t lip).choose_spec.1

/-- Continuity of the strong orbit suffices to identify the strict
derivative of its image in the weak space. -/
theorem strict_orbit [CompleteSpace F] (u : E) {v : W → E} (hv : Continuous v)
    (eq : ∀ b x, r.ev x (ι (v b)) = r.ev (t.σ b x) (ι u)) (b : W) :
    HasStrictFDerivAt (fun d => ι (v d)) (c.drift t lip b (v b)) b := by
  apply hasStrictFDerivAt_of_eval r.ev r.sep ((c.smooth_drift t lip).continuous.clm_apply hv)
  intro p x
  simp_rw [eq]
  obtain ⟨onK,offK⟩ := (c.generator t lip).choose_spec.2
  unfold drift
  by_cases hx : x ∈ a.e i '' t.K
  · obtain ⟨z,hz,rfl⟩ := hx
    rw [onK p (v p) z hz]
    exact t.hasFDerivAt_velocity (eq p) (c.regular (v p) i) (t.sub hz)
  · rw [offK p (v p) x hx]
    exact t.hasFDerivAt_outside p _ hx

end Kahler.ComplexCover.Coordinates

