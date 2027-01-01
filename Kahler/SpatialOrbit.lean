module

public import Kahler.SmoothOrbit
public import Kahler.SpatialLift
import Kahler.DerivativeEval
import Kahler.HolderSpaces.JetFamilyComp
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Tactic.Choose

/-! # Strong path orbits from spatial regularity

Combine a finite-dimensional displacement and a spatial coordinate into
one smooth variable. A compact spectator parameter, such as time on a
closed interval, is kept inside the continuous path norm. No derivatives
in that parameter enter the argument.
-/
@[expose] public section
namespace Kahler
open Set Filter Function Little
open scoped ContDiff Topology NNReal

variable {A P W : Type*} [TopologicalSpace A] {s : Set A} [CompactSpace s]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

namespace SmoothPathGerms
variable {V : Set W} {f : P → A → W → ℝ}
  (h : SmoothPathGerms (fun r (z : P × W) => f z.1 r z.2) s (univ ×ˢ V)) (op : IsOpen V)

include h op

/-- Retain the displacement as a continuous parameter when taking
spatial jets. The affine inclusion into the product is an isometry. -/
theorem spatialJet {β : ℝ} (hb : 0 < β) (lt : β < 1)
    (q : P × ↥s) {x : W} (hx : x ∈ V) :
    JetFamilyAt β (fun z : P × ↥s => f z.1 z.2) q x := by
  have outer := h.jetFamilyAt hb lt (isOpen_univ.prod op) q.2
    (show (q.1,x) ∈ univ ×ˢ V from ⟨mem_univ _,hx⟩)
  have inner := JetFamilyAt.of_contDiffAt (f := fun b : P => fun y : W => (b,y))
    (p := q.1) (x := x) hb lt contDiffAt_id
  refine (outer.reparam (g := Prod.snd) continuousAt_snd).comp
    (f := fun (p : P × ↥s) (z : P × W) => f z.1 p.2 z.2)
    (g := fun (p : P × ↥s) (z : W) => (p.1,z)) hb
    (inner.reparam (g := Prod.fst) continuousAt_fst) ⟨1,Eventually.of_forall fun z => ?_⟩
  simp only [Prod.dist_eq,dist_self,max_eq_right dist_nonneg,NNReal.coe_one,one_mul,le_refl]

/-- A fixed partial derivative is again smooth in the joint variables
in the uniform path norm. -/
theorem parameterDerivative (v : P) :
    SmoothPathGerms (fun r (z : P × W) => _root_.fderiv ℝ (fun p => f p r z.2) z.1 v) s
      (univ ×ˢ V) := by
  intro z hz
  obtain ⟨g,reg,val⟩ := h.fderiv z hz
  let L := (ContinuousLinearMap.apply ℝ ℝ (v,(0:W))).compLeftContinuous ℝ ↥s
  refine ⟨L ∘ g,L.contDiff.contDiffAt.comp 0 reg,?_⟩
  have near : Tendsto (fun b => z + b) (𝓝 0) (𝓝 z) := by
    simpa [Pi.add_def] using ((continuous_const (y := z)).add continuous_id).tendsto (0 : P × W)
  filter_upwards [val,near.eventually ((isOpen_univ.prod op).eventually_mem hz)] with b hb mem r
  let F (u : P × W) := f u.1 r u.2
  have diff : DifferentiableAt ℝ F (z+b) :=
    (h.contDiffAt r.property mem).differentiableAt (by simp)
  have d := diff.hasFDerivAt.comp (z+b).1 (hasFDerivAt_prodMk_left (z+b).1 (z+b).2)
  exact (DFunLike.congr_fun (hb r) (v,0)).trans (DFunLike.congr_fun d.fderiv.symm v)

end SmoothPathGerms

namespace ComplexCover
variable {I κ X : Type*} [Fintype I] [MetricSpace X] {a : ComplexCover I κ X}
local notation "Z" => I → ℂ

omit [FiniteDimensional ℝ P] in
/-- Smooth action in space and displacement, with the entire path retained
in one local representative. -/
theorem SpatiallySmoothOn.action {U : A → X → ℝ} (reg : a.SpatiallySmoothOn U s)
    {σ : P → X → X} (ct : Continuous (uncurry σ)) (sm : a.SmoothAction σ) (i : κ) :
    SmoothPathGerms (fun r (z : P × Z) => U r (σ z.1 (a.e i z.2))) s
      (univ ×ˢ (a.e i).source) := by
  intro z hz
  let y (q : P × Z) := σ q.1 (a.e i q.2)
  obtain ⟨j,hj⟩ := a.covers (y z)
  have cy : ContinuousAt y z := ct.continuousAt.comp
    (f := fun q : P × Z => (q.1,a.e i q.2))
    (continuousAt_fst.prodMk_nhds ((a.e i).continuousAt hz.2 |>.comp continuousAt_snd))
  let g := (a.e j).symm ∘ y
  have dg : ContDiffAt ℝ ∞ g z := sm z.1 i j z.2 hz.2 hj
  obtain ⟨w,dw,eq⟩ := (reg j).representative ((a.e j).map_target hj)
  have comp : ContDiffAt ℝ ∞ (w ∘ g) (z+0) := by rw [add_zero]; exact dw.comp z dg
  have shift : ContDiffAt ℝ ∞ (fun b => z + b) 0 := contDiffAt_const.add contDiffAt_id
  refine ⟨_,comp.comp 0 shift,?_⟩
  have near := shift.continuousAt.tendsto
  rw [add_zero] at near
  filter_upwards [near.eventually (dg.continuousAt.eventually eq),
    near.eventually (cy.eventually ((a.e j).open_target.eventually_mem hj))] with b hb mem r
  exact (hb r).trans (congrArg (U r) ((a.e j).right_inv mem))

namespace Coordinates
variable [Fintype κ] [CompactSpace X]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : E →L[ℝ] F} {r : Realization X F}
  (c : Coordinates a ι r) (lip : ∀ i, ChartBiLip (a.e i))
  {f : P → A → X → ℝ}
  (h : ∀ i, SmoothPathGerms (fun t (z : P × (I → ℂ)) => f z.1 t (a.e i z.2)) s
    (univ ×ˢ (a.e i).source))

include c lip h

private theorem lift_paths :
    ∃ u : P → C(↥s,E), Continuous u ∧ ∀ b (t : s) x, r.ev x (ι (u b t)) = f b t x := by
  obtain ⟨w,cw,hw⟩ := c.lift_family lip (f := fun z : P × ↥s => f z.1 z.2)
    fun i p _ hx => (h i).spatialJet (f := fun b t y => f b t (a.e i y))
      (a.e i).open_source r.pos r.lt p hx
  let u (p : P) : C(↥s,E) := ⟨fun t => w (p,t),cw.comp (continuous_const.prodMk continuous_id)⟩
  exact ⟨u,ContinuousMap.continuous_of_continuous_uncurry u cw,fun p t => hw (p,t)⟩

/-- Smoothness in a finite-dimensional parameter, uniformly along a
continuous path, from joint smoothness into scalar paths in each chart. -/
theorem smooth_paths {u : P → C(↥s,E)}
    (e : ∀ b (t : s) x, r.ev x (ι (u b t)) = f b t x) : ContDiff ℝ ∞ u := by
  let ev (y : ↥s × X) := ((r.ev y.2).comp ι).comp (ContinuousMap.evalCLM ℝ y.1)
  have sep (v w : C(↥s,E)) (eq : ∀ y, ev y v = ev y w) : v = w :=
    ContinuousMap.ext fun t => c.injective (r.sep _ _ fun x => eq (t,x))
  refine contDiff_infty.mpr fun k => ?_
  induction k generalizing u f with
  | zero =>
    obtain ⟨w,reg,val⟩ := c.lift_paths lip h
    rw [Nat.cast_zero,contDiff_zero]
    exact reg.congr fun p => sep _ _ fun y => (val p y.1 y.2).trans (e p y.1 y.2).symm
  | succ k ih =>
    let df (p : P) (t : A) (x : X) := fderiv ℝ (fun q => f q t x) p
    have dir (v : P) (i : κ) := (h i).parameterDerivative (f := fun b t y => f b t (a.e i y))
      (a.e i).open_source v
    choose w _ val using fun v => c.lift_paths lip (f := fun p t x => df p t x v) (dir v)
    choose D eq using fun p => linear_of_evaluations ev sep
      (fun y => df p y.1 y.2) (fun v => w v p) (fun v y => val v p y.1 y.2)
    have reg : ContDiff ℝ k D := by
      refine contDiff_clm_apply_iff.mpr fun v => ih (f := fun p t x => df p t x v) (dir v) ?_
      exact fun p t x => DFunLike.congr_fun (eq p (t,x)) v
    let : CompleteSpace E := (completeSpace_congr (e := c.equiv.toEquiv)
      c.equiv.isUniformEmbedding).mpr inferInstance
    rw [Nat.cast_succ,contDiff_succ_iff_hasFDerivAt]
    refine ⟨D,reg,hasFDerivAt_of_eval ev sep reg.continuous ?_⟩
    intro p y
    have diff : ContDiffAt ℝ ∞ (fun q => f q y.1 y.2) p := by
      have reg := (h (a.index y.2)).contDiffAt y.1.property
        (show (p,a.point y.2) ∈ univ ×ˢ (a.e (a.index y.2)).source
          from ⟨mem_univ _,a.point_mem _⟩)
      simpa only [comp_def,id_eq,a.point_eq] using
        reg.comp (f := fun q => (q,a.point y.2)) p (contDiffAt_id.prodMk contDiffAt_const)
    rw [eq p y]
    exact (diff.differentiableAt (by simp)).hasFDerivAt.congr_of_eventuallyEq
      (Eventually.of_forall fun q => e q y.1 y.2)

omit h in
theorem smooth_path_orbit {U : A → X → ℝ} (reg : a.SpatiallySmoothOn U s)
    {i : κ} {y : Z} (t : ChartTranslation (a.e i) y) {v : Z → C(↥s,E)}
    (eq : ∀ b (p : s) x, r.ev x (ι (v b p)) = U p (t.σ b x)) : ContDiffAt ℝ ∞ v 0 :=
  (c.smooth_paths lip (f := fun b p x => U p (t.σ b x))
    (reg.action (σ := fun b => t.σ b) t.continuous (smoothAction_translation t)) eq).contDiffAt

end Coordinates
end ComplexCover
end Kahler
