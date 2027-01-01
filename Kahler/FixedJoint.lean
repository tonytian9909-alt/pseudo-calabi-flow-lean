module

public import Kahler.CoverMap
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! # Pullback of scalar fields including parameter endpoints

The spatial change is smooth in an open chart. Joint regularity of the
original family may be one-sided in the parameter.
-/
@[expose] public section
namespace Kahler.ComplexCover.MapsHolomorphically
open Set Filter
open scoped Topology ContDiff

variable {I κ X : Type*} [Fintype I] [DecidableEq I] [TopologicalSpace X]
  {a : ComplexCover I κ X} {σ : X → X} (hol : a.MapsHolomorphically σ)

include hol in
theorem joint_closed {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {D : Set P} {k : WithTop ℕ∞} (hk : k ≤ ∞) {u : P → X → ℝ}
    (reg : ∀ i, ContDiffOn ℝ k (fun z : P × (I → ℂ) => u z.1 (a.e i z.2))
      (D ×ˢ (a.e i).source)) (i : κ) :
    ContDiffOn ℝ k (fun z : P × (I → ℂ) => u z.1 (σ (a.e i z.2)))
      (D ×ˢ (a.e i).source) := by
  rintro ⟨p,y⟩ ⟨hp,hy⟩
  obtain ⟨j,hj⟩ := a.covers (σ (a.e i y))
  let g := a.inCharts σ i j
  have mem : (p,g y) ∈ D ×ˢ (a.e j).source := ⟨hp,(a.e j).map_target hj⟩
  have hg := ((hol.smooth hy hj).restrict_scalars ℝ).of_le hk
  have change : ContDiffAt ℝ k (fun z : P × (I → ℂ) => (z.1,g z.2)) (p,y) :=
    contDiffAt_fst.prodMk (hg.comp (f := Prod.snd) (p,y) contDiffAt_snd)
  refine ((reg j _ mem).comp_of_preimage_mem_nhdsWithin (p,y) change.contDiffWithinAt
    ?_).congr_of_eventuallyEq_of_mem ?_ ⟨hp,hy⟩
  · have src := change.continuousAt.snd.eventually ((a.e j).open_source.eventually_mem mem.2)
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds src] with z hz hsrc
    exact ⟨hz.1,hsrc⟩
  · have ev := (continuousAt_snd (p := (p,y))).eventually (hol.chart_local hy hj)
    filter_upwards [mem_nhdsWithin_of_mem_nhds ev] with z hz
    exact congrArg (u z.1) hz.symm

end Kahler.ComplexCover.MapsHolomorphically
