module

public import Kahler.SpatialPath
import Kahler.DerivativeEval
import Kahler.Superposition
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # From joint smoothness to spatial regularity in the uniform path norm

Restrict the joint derivative to spatial directions and lift it pointwise
to the continuous path space. Evaluations separate paths, so this lift is
the Fréchet derivative in the uniform norm. All time derivatives below are
relative to the given parameter set, including its endpoints.
-/
@[expose] public section
namespace Kahler
open Set Filter Function
open scoped Topology ContDiff

section Paths
variable {T W B : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
  {s : Set T} [CompactSpace s] {D : Set W}

/-- A family of continuous paths agreeing with a jointly smooth function
is spatially smooth in the supremum norm. Only the spatial set is open. -/
theorem contDiffOn_paths_of_joint (unique : UniqueDiffOn ℝ s) (op : IsOpen D)
    {f : T × W → B} (h : ContDiffOn ℝ ∞ f (s ×ˢ D)) {u : W → C(↥s, B)}
    (eq : ∀ y ∈ D, ∀ t : s, u y t = f (t, y)) : ContDiffOn ℝ ∞ u D := by
  refine contDiffOn_infty.mpr fun k => ?_
  induction k generalizing f u with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    apply ContinuousMap.continuousOn_of_continuousOn_uncurry
    have swap : Continuous (fun z : W × ↥s => (z.2.val,z.1)) :=
      (continuous_subtypeVal.comp continuous_snd).prodMk continuous_fst
    exact (h.continuousOn.comp (swap.continuousOn (s := D ×ˢ univ))
      (fun z hz => ⟨z.2.property,hz.1⟩)).congr fun z hz => eq _ hz.1 _
  | succ k ih =>
    let g := fderivWithin ℝ f (s ×ˢ D)
    have hg : ContDiffOn ℝ ∞ g (s ×ˢ D) :=
      h.fderivWithin (unique.prod op.uniqueDiffOn) (by simp)
    let path (y : W) := ContinuousMap.mkD (fun t : s => g (t,y)) 0
    let lift : W →L[ℝ] C(↥s,T × W) :=
      (ContinuousLinearMap.const ℝ _).comp (ContinuousLinearMap.inr ℝ T W)
    let L (y) := (Superposition.applyFamily (path y)).comp lift
    have val (y) (hy : y ∈ D) (t : s) (v : W) : L y v t = g (t,y) (0,v) := by
      have ct : Continuous (fun r : s => g (r,y)) :=
        hg.continuousOn.comp_continuous (continuous_subtypeVal.prodMk continuous_const)
          (fun r => ⟨r.property,hy⟩)
      exact DFunLike.congr_fun (ContinuousMap.mkD_apply_of_continuous ct) (0,v)
    have reg : ContDiffOn ℝ k L D := by
      refine contDiffOn_clm_apply.mpr fun v =>
        ih (f := fun z => g z (0,v)) (hg.clm_apply contDiffOn_const) ?_
      exact fun y hy t => val y hy t v
    rw [Nat.cast_succ, contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn op.uniqueDiffOn]
    refine ⟨by simp,L,reg,fun x hx => HasFDerivAt.hasFDerivWithinAt ?_⟩
    refine hasFDerivAt_of_eval_on (ContinuousMap.evalCLM ℝ)
      (fun _ _ e => ContinuousMap.ext e) op reg.continuousOn ?_ hx
    intro y hy t
    have deriv := (h.differentiableOn (by simp) (t,y) ⟨t.property,hy⟩).hasFDerivWithinAt
    have space := deriv.comp_hasFDerivAt y (hasFDerivAt_prodMk_right t.val y)
      ((op.eventually_mem hy).mono fun _ hz => ⟨t.property,hz⟩)
    have same : (ContinuousMap.evalCLM ℝ t).comp (L y) =
        (g (t,y)).comp (ContinuousLinearMap.inr ℝ T W) :=
      ContinuousLinearMap.ext (val y hy t)
    rw [same]
    exact space.congr_of_eventuallyEq ((op.eventually_mem hy).mono fun z hz => eq z hz t)

theorem SmoothPathGerms.of_joint (unique : UniqueDiffOn ℝ s) (op : IsOpen D)
    {f : T → W → B} (h : ContDiffOn ℝ ∞ (uncurry f) (s ×ˢ D)) :
    SmoothPathGerms f s D := by
  let u (y : W) := ContinuousMap.mkD (fun t : s => f t y) 0
  have eq (y) (hy : y ∈ D) (t : s) : u y t = f t y :=
    ContinuousMap.mkD_apply_of_continuous (h.continuousOn.uncurry_right y hy).domRestrict
  have reg := contDiffOn_paths_of_joint unique op h (u := u) eq
  intro y hy
  have add : ContDiffAt ℝ ∞ (fun b => y + b) 0 := contDiffAt_const.add contDiffAt_id
  have mem : y + 0 ∈ D := by simpa using hy
  refine ⟨_,(reg.contDiffAt (op.mem_nhds mem)).comp 0 add,?_⟩
  exact (add.continuousAt.eventually (op.eventually_mem mem)).mono fun _ hz => eq _ hz

end Paths

namespace ComplexCover
variable {I κ X : Type*} [Fintype I] [TopologicalSpace X] {a : ComplexCover I κ X}
  {U : ℝ → X → ℝ} {l r : ℝ}

theorem spatiallySmoothOn_of_joint (lt : l < r)
    (h : ∀ i, ContDiffOn ℝ ∞ (fun z : ℝ × (I → ℂ) => U z.1 (a.e i z.2))
      (Icc l r ×ˢ (a.e i).source)) : a.SpatiallySmoothOn U (Icc l r) :=
  fun i => SmoothPathGerms.of_joint (uniqueDiffOn_Icc lt) (a.e i).open_source (h i)

theorem joint_time_derivative_on {s : Set ℝ} (unique : UniqueDiffOn ℝ s)
    (h : ∀ i, ContDiffOn ℝ ∞ (fun z : ℝ × (I → ℂ) => U z.1 (a.e i z.2))
      (s ×ˢ (a.e i).source)) :
    ∀ i, ContDiffOn ℝ ∞ (fun z : ℝ × (I → ℂ) =>
      derivWithin (fun t => U t (a.e i z.2)) s z.1) (s ×ˢ (a.e i).source) := by
  intro i
  have reg := (h i).fderivWithin (unique.prod (a.e i).open_source.uniqueDiffOn)
    (m := ∞) (by simp)
  refine (reg.clm_apply (contDiffOn_const (c := (1,0)))).congr fun p hp => ?_
  have d := ((h i).differentiableOn (by simp) p hp).hasFDerivWithinAt
  exact (d.comp_hasDerivWithinAt (s := s) (t := s ×ˢ (a.e i).source) p.1
    (((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2)).hasDerivWithinAt)
    (fun _ ht => ⟨ht,hp.2⟩)).derivWithin (unique _ hp.1)

theorem joint_time_derivative (lt : l < r)
    (h : ∀ i, ContDiffOn ℝ ∞ (fun z : ℝ × (I → ℂ) => U z.1 (a.e i z.2))
      (Icc l r ×ˢ (a.e i).source)) :
    ∀ i, ContDiffOn ℝ ∞ (fun z : ℝ × (I → ℂ) =>
      derivWithin (fun t => U t (a.e i z.2)) (Icc l r) z.1) (Icc l r ×ˢ (a.e i).source) :=
  joint_time_derivative_on (a := a) (U := U) (uniqueDiffOn_Icc lt) h

end ComplexCover
end Kahler
