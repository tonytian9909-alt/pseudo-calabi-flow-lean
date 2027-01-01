module

public import Kahler.ConvexParameter
public import Kahler.SmoothPotential
public import Kahler.TranslationSmooth
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Tactic.Choose

/-! # Smooth scalar families in the strong little Hölder space

Three joint derivatives suffice for continuity in the strong norm. For each
additional derivative, lift the parameter derivative applied to a fixed
vector. Finite dimensionality recovers operator regularity from those lifts.
In particular the orbit of a fixed smooth scalar is smooth, even though the
joint action on arbitrary strong data is only used through continuity.
-/
@[expose] public section
namespace Kahler.ComplexCover.Coordinates
open Little Set Filter Function
open scoped ContDiff Topology

variable {I κ X P E F : Type*} [Fintype I] [Fintype κ] [MetricSpace X] [CompactSpace X]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {a : ComplexCover I κ X} {ι : E →L[ℝ] F} {r : Realization X F}
  (c : Coordinates a ι r) (lip : ∀ i, ChartBiLip (a.e i))
  {U : Set P} (cv : Convex ℝ U) (unique : UniqueDiffOn ℝ U)

local notation "W" => I → ℂ

/-- Assemble directional lifts into a continuous linear map. The separating
evaluations give linearity, and the source is finite dimensional. -/
theorem linear_of_evaluations {Y : Type*} (ev : Y → E →L[ℝ] ℝ)
    (sep : ∀ y z, (∀ x, ev x y = ev x z) → y = z)
    (g : Y → P →L[ℝ] ℝ) (v : P → E) (e : ∀ s x, ev x (v s) = g x s) :
    ∃ L : P →L[ℝ] E, ∀ x, (ev x).comp L = g x := by
  let T : P →ₗ[ℝ] E := {
    toFun := v
    map_add' := fun s t => sep _ _ fun x => by rw [map_add, e, e, e, map_add]
    map_smul' := fun a s => sep _ _ fun x => by rw [map_smul, e, e, map_smul, RingHom.id_apply] }
  exact ⟨T.toContinuousLinearMap,fun x => ContinuousLinearMap.ext fun s => e s x⟩

include c lip cv unique

/-- A jointly `C^(3+k)` family lifts to a `C^k` strong family on a convex
parameter domain. No extension past the boundary is needed. -/
theorem lift_order (k : ℕ) {f : P → X → ℝ}
    (h : ∀ i, ContDiffOn ℝ (3+k) (fun q : P × W => f q.1 (a.e i q.2))
      (U ×ˢ (a.e i).source)) :
    ∃ u : P → E, ContDiffOn ℝ k u U ∧ ∀ p ∈ U, ∀ x, r.ev x (ι (u p)) = f p x := by
  let ev (x : X) := (r.ev x).comp ι
  have sep (y z : E) (eq : ∀ x, ev x y = ev x z) := c.injective (r.sep _ _ eq)
  induction k generalizing f with
  | zero =>
    simp only [Nat.cast_zero,add_zero,contDiffOn_zero] at h ⊢
    exact c.lift_joint_on lip cv h
  | succ k ih =>
    rw [Nat.cast_succ,← add_assoc] at h
    obtain ⟨u,_,hu⟩ := c.lift_joint_on lip cv (f := f)
      (fun i => (h i).of_le (le_self_add.trans le_self_add))
    let df (p : P) (x : X) := fderivWithin ℝ (fun q => f q x) U p
    have partials (s : P) (i : κ) :
        ContDiffOn ℝ (3+k) (fun z : P × W => df z.1 (a.e i z.2) s)
          (U ×ˢ (a.e i).source) := by
      have dom := unique.prod (a.e i).open_source.uniqueDiffOn
      refine (((h i).fderivWithin dom le_rfl).clm_apply (contDiffOn_const (c := (s,0)))).congr ?_
      intro z hz
      have der := ((h i).differentiableOn (by simp) z hz).hasFDerivWithinAt
      have d := der.comp z.1 (hasFDerivAt_prodMk_left z.1 z.2).hasFDerivWithinAt
        (s := U) (t := U ×ˢ (a.e i).source) (fun _ ht => ⟨ht,hz.2⟩)
      exact DFunLike.congr_fun (d.fderivWithin (unique z.1 hz.1)) s
    choose v reg val using fun s => ih (f := fun p x => df p x s) (partials s)
    have make (p : P) : ∃ L : P →L[ℝ] E, p ∈ U → ∀ x, (ev x).comp L = df p x := by
      by_cases hp : p ∈ U
      · obtain ⟨L,e⟩ := linear_of_evaluations ev sep (df p) (fun s => v s p) (fun s x => val s p hp x)
        exact ⟨L,fun _ => e⟩
      · exact ⟨0,fun h => (hp h).elim⟩
    choose D eq using make
    have smooth : ContDiffOn ℝ k D U := by
      refine contDiffOn_clm_apply.mpr fun s => (reg s).congr fun p hp => sep _ _ fun x => ?_
      exact (DFunLike.congr_fun (eq p hp x) s).trans (val s p hp x).symm
    refine ⟨u,?_,hu⟩
    rw [Nat.cast_succ,contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn unique]
    refine ⟨by simp,D,smooth,fun p hp => ?_⟩
    let : CompleteSpace E := (completeSpace_congr (e := c.equiv.toEquiv)
      c.equiv.isUniformEmbedding).mpr inferInstance
    apply hasFDerivWithinAt_of_eval ev sep cv smooth.continuousOn _ hp
    intro b hb x
    have point : ContDiffOn ℝ (3+k+1) (fun q => f q x) U := by
      exact ((h (a.index x)).comp (contDiffOn_id.prodMk (contDiffOn_const (c := a.point x)))
        (fun _ hq => ⟨hq,a.point_mem x⟩)).congr fun q _ => congrArg (f q) (a.point_eq x).symm
    rw [eq b hb x]
    exact ((point.differentiableOn (by simp) b hb).hasFDerivWithinAt).congr
      (fun q hq => hu q hq x) (hu b hb x)

theorem smooth_joint (u : P → E)
    (h : ∀ i, ContDiffOn ℝ ∞ (fun q : P × W => r.ev (a.e i q.2) (ι (u q.1)))
      (U ×ˢ (a.e i).source)) : ContDiffOn ℝ ∞ u U := by
  refine contDiffOn_infty.mpr fun k => ?_
  obtain ⟨v,reg,e⟩ := c.lift_order lip cv unique k (f := fun q x => r.ev x (ι (u q)))
    (fun i => (h i).of_le (by simp))
  exact reg.congr fun p hp => c.injective (r.sep _ _ fun x => (e p hp x).symm)

omit cv unique in
/-- Smoothness of the strong orbit requires smoothness only of the fixed
initial scalar. The spatial action need not preserve the complex structure. -/
theorem smooth_orbit {σ : P → X → X} (ct : Continuous (uncurry σ)) (sm : a.SmoothAction σ)
    {g : X → ℝ} (hg : a.SmoothScalar g) {v : P → E}
    (eq : ∀ p x, r.ev x (ι (v p)) = g (σ p x)) : ContDiff ℝ ∞ v := by
  apply contDiffOn_univ.mp
  apply c.smooth_joint lip (convex_univ) uniqueDiffOn_univ
  rintro i ⟨p,z⟩ ⟨_,hz⟩
  let y (q : P × W) := σ q.1 (a.e i q.2)
  obtain ⟨j,hj⟩ := a.covers (y (p,z))
  have reg := (hg j).contDiffAt ((a.e j).open_source.mem_nhds ((a.e j).map_target hj))
  have cy : ContinuousAt y (p,z) := ct.continuousAt.comp
    (f := fun q : P × W => (q.1,a.e i q.2))
    (continuousAt_fst.prodMk_nhds ((a.e i).continuousAt hz |>.comp continuousAt_snd))
  apply ContDiffAt.contDiffWithinAt
  refine (reg.comp (p,z) (sm p i j z hz hj)).congr_of_eventuallyEq ?_
  filter_upwards [cy.eventually ((a.e j).open_target.eventually_mem hj)] with q hq
  exact (eq q.1 _).trans (congrArg g ((a.e j).right_inv hq).symm)

end Kahler.ComplexCover.Coordinates
