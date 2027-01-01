module

public import Kahler.SpatialPath
public import Kahler.JointStrong
import Kahler.ConvexParameter

/-! # Lifting continuous families with smooth spatial dependence

Differentiate in the path space, then evaluate at one parameter. A
single local Lipschitz estimate in the uniform norm controls all the
spatial increments at once. The parameter only needs a topology.
-/
@[expose] public section
namespace Kahler
open Set Filter Little
open scoped Topology ContDiff

variable {A : Type*} [TopologicalSpace A] {s : Set A} [CompactSpace s]

namespace SmoothPathGerms
variable {W B : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  {f : A → W → B} {U : Set W} {x : W} {β : ℝ}

theorem familyAt (h : SmoothPathGerms f s U) (hb : 0 < β) (lt : β < 1) (p : s)
    (hx : x ∈ U) : FamilyAt β (fun t : s => f t.val) p x := by
  obtain ⟨g,hg,eq⟩ := h.representative hx
  have ct : ContinuousAt (fun q : s × W => g q.2 q.1) (p,x) :=
    (hg.continuousAt.comp continuousAt_snd).eval continuousAt_fst
  obtain ⟨K,V,hV,lip⟩ := (hg.of_le (m := 1) (by simp)).exists_lipschitzOnWith
  apply FamilyAt.congr (f := fun t y => g y t) (FamilyAt.of_lip hb lt ct ⟨K,?_⟩)
  · filter_upwards [continuousAt_snd.eventually eq] with q hq
    exact (hq q.1).symm
  · filter_upwards [continuousAt_snd.fst.preimage_mem_nhds hV,
      continuousAt_snd.snd.preimage_mem_nhds hV] with q hy hz
    exact (ContinuousMap.dist_apply_le_dist q.1).trans (lip.dist_le_mul _ hy _ hz)

variable [FiniteDimensional ℝ W]

/-- A path-valued linear map defines a continuous family of operators.
Continuity in operator norm follows by testing on the finite-dimensional
source. The target may be infinite-dimensional. -/
noncomputable def pathLinear (S W B : Type*) [TopologicalSpace S] [CompactSpace S]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup B] [NormedSpace ℝ B] :
    (W →L[ℝ] C(S,B)) →L[ℝ] C(S,W →L[ℝ] B) where
  toFun L := ⟨fun t => (ContinuousMap.evalCLM ℝ t).comp L,
    continuous_clm_apply.mpr fun v => (L v).continuous⟩
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl
  cont := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    apply continuous_clm_apply.mpr
    intro v
    exact (continuous_fst.clm_apply (continuous_const (y := v))).eval continuous_snd

/-- Spatial differentiation preserves smooth path-valued germs. -/
theorem fderiv (h : SmoothPathGerms f s U) :
    SmoothPathGerms (fun t => fderiv ℝ (f t)) s U := by
  intro y hy
  obtain ⟨g,reg,eq⟩ := h.representative hy
  let L := pathLinear ↥s W B
  have shift : ContDiffAt ℝ ∞ (fun b => y + b) 0 := contDiffAt_const.add contDiffAt_id
  have near : Tendsto (fun b => y + b) (𝓝 0) (𝓝 y) := by
    simpa using shift.continuousAt.tendsto
  have smooth : ContDiff ℝ ∞ L := ContinuousLinearMap.contDiff (𝕜 := ℝ)
    (E := W →L[ℝ] C(↥s,B)) (F := C(↥s,W →L[ℝ] B)) L
  have dg := smooth.contDiffAt.comp y (reg.fderiv_right (m := ∞) (by simp))
  have translated : ContDiffAt ℝ ∞ (L ∘ _root_.fderiv ℝ g) (y+0) := by simpa using dg
  refine ⟨_,translated.comp (f := fun b => y + b) 0 shift,?_⟩
  filter_upwards [near.eventually (eventually_eventually_nhds.mpr eq),
    near.eventually ((reg.of_le (m := 1) (by simp)).eventually (by simp))] with b hb db t
  let ev : C(↥s,B) →L[ℝ] B := ContinuousMap.evalCLM ℝ t
  have agree : ev ∘ g =ᶠ[𝓝 (y+b)] f t := hb.mono fun _ hz => hz t
  have d := ev.hasFDerivAt.comp (y+b) (db.differentiableAt one_ne_zero).hasFDerivAt
  exact d.fderiv.symm.trans agree.fderiv_eq

theorem jetFamilyAt (h : SmoothPathGerms f s U) (hb : 0 < β) (lt : β < 1)
    (op : IsOpen U) (p : s) (hx : x ∈ U) :
    JetFamilyAt β (fun t : s => f t.val) p x := by
  refine ⟨?_, h.familyAt hb lt p hx, h.fderiv.familyAt hb lt p hx,
    h.fderiv.fderiv.familyAt hb lt p hx⟩
  filter_upwards [continuousAt_snd.eventually (op.eventually_mem hx)] with q hq
  exact (h.contDiffAt q.1.property hq).of_le (by simp)

end SmoothPathGerms

/-- Lift spatial regularity to a continuous strong path, also at the
endpoints. The lift is specified only on the parameter set. -/
theorem ComplexCover.Coordinates.lift_spatial {I κ X E F : Type*}
    [Fintype I] [Fintype κ] [MetricSpace X] [CompactSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a : ComplexCover I κ X} {ι : E →L[ℝ] F} {r : Realization X F}
    (c : a.Coordinates ι r) (lip : ∀ i, ChartBiLip (a.e i))
    {U : A → X → ℝ} (reg : a.SpatiallySmoothOn U s) :
    ∃ v : A → E, ContinuousOn v s ∧ ∀ t ∈ s, ∀ x, r.ev x (ι (v t)) = U t x :=
  c.lift_family_on lip fun i p _ hx =>
    (reg i).jetFamilyAt r.pos r.lt (a.e i).open_source p hx

end Kahler
