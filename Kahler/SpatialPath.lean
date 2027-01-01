module

public import Kahler.CompatibleRegularity
public import Kahler.PathDerivatives

/-! # Spatial regularity with a compact parameter set

Local smoothness into the space of continuous paths is unchanged by a
change of atlas. No time derivatives or extensions are needed.
-/
@[expose] public section
namespace Kahler.ComplexCover
open Set Filter
open scoped ContDiff Topology

variable {I κ J X A : Type*} [Fintype I] [TopologicalSpace X] [TopologicalSpace A]
  {a : ComplexCover I κ X} {c : ComplexCover I J X}
  {s : Set A} [CompactSpace s] {U : A → X → ℝ}

def SpatiallySmoothOn (a : ComplexCover I κ X) (U : A → X → ℝ)
    (s : Set A) [CompactSpace s] : Prop :=
  ∀ i, SmoothPathGerms (fun t => U t ∘ a.e i) s (a.e i).source

theorem Compatible.spatiallySmoothOn (h : a.Compatible c) (reg : c.SpatiallySmoothOn U s) :
    a.SpatiallySmoothOn U s := by
  intro i y hy
  obtain ⟨j,hj⟩ := c.covers (a.e i y)
  let g := (c.e j).symm ∘ a.e i
  have hg : ContDiffAt ℝ ∞ g y := (h.transition_smooth i j).contDiffAt
    (((a.e i).isOpen_inter_preimage (c.e j).open_target).mem_nhds ⟨hy,hj⟩)
  obtain ⟨w,sm,eq⟩ := (reg j).representative ((c.e j).map_target hj)
  have shift : ContDiffAt ℝ ∞ (fun b => y + b) 0 := contDiffAt_const.add contDiffAt_id
  have cg : ContDiffAt ℝ ∞ (fun b => g (y+b)) 0 :=
    (show ContDiffAt ℝ ∞ g (y+0) by simpa using hg).comp _ shift
  have cw : ContDiffAt ℝ ∞ w (g (y+0)) := by simpa [g] using sm
  refine ⟨_,cw.comp (f := fun b => g (y+b)) 0 cg,?_⟩
  have toY := shift.continuousAt.tendsto
  have toG := cg.continuousAt.tendsto
  rw [add_zero] at toY toG
  filter_upwards [toG.eventually eq,toY.eventually
    (((a.e i).continuousAt hy).eventually ((c.e j).open_target.eventually_mem hj))]
    with z hz mem t
  exact (hz t).trans (congrArg (U t) ((c.e j).right_inv mem))

namespace SpatiallySmoothOn

theorem slice (reg : a.SpatiallySmoothOn U s) {t : A} (ht : t ∈ s) :
    a.SmoothScalar (U t) :=
  fun i => (reg i).contDiffOn ht

theorem congr {V : A → X → ℝ} (reg : a.SpatiallySmoothOn U s) (e : EqOn U V s) :
    a.SpatiallySmoothOn V s := by
  intro i y hy
  obtain ⟨w,dw,eq⟩ := reg i y hy
  refine ⟨w,dw,?_⟩
  filter_upwards [eq] with z hz t
  exact (hz t).trans (congrFun (e t.2) _)

theorem sub {V : A → X → ℝ}
    (reg : a.SpatiallySmoothOn U s) (other : a.SpatiallySmoothOn V s) :
    a.SpatiallySmoothOn (fun t => U t - V t) s := by
  intro i y hy
  obtain ⟨u,du,eu⟩ := reg i y hy
  obtain ⟨v,dv,ev⟩ := other i y hy
  refine ⟨_,du.sub dv,?_⟩
  filter_upwards [eu,ev] with z e f t
  exact congrArg₂ (· - ·) (e t) (f t)

theorem const {ψ : X → ℝ} (sm : a.SmoothScalar ψ) :
    a.SpatiallySmoothOn (fun _ => ψ) s := by
  intro i y hy
  let L : ℝ →L[ℝ] C(↥s,ℝ) := ContinuousLinearMap.const ℝ _
  have h : ContDiffAt ℝ ∞ (ψ ∘ a.e i) (y + 0) := by
    rw [add_zero]
    exact (sm i).contDiffAt ((a.e i).open_source.mem_nhds hy)
  exact ⟨_,L.contDiff.contDiffAt.comp 0
    (h.comp 0 (contDiffAt_const.add contDiffAt_id)),Eventually.of_forall fun _ _ => rfl⟩

theorem derivatives [T2Space A] (reg : a.SpatiallySmoothOn U s) (i : κ) (k : ℕ) :
    ContinuousOn (fun z : A × (I → ℂ) => iteratedFDeriv ℝ k (U z.1 ∘ a.e i) z.2)
      (s ×ˢ (a.e i).source) :=
  (reg i).continuousOn_iteratedFDeriv k

end SpatiallySmoothOn
end Kahler.ComplexCover
