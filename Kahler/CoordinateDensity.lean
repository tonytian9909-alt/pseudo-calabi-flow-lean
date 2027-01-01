module

public import Kahler.OrbitDensity
public import Kahler.CoordinatePullback
public import Kahler.HolderSpaces.JetCoverSmooth

/-! # Smooth scalars in both little Hölder spaces -/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover
open Set Little Filter
open scoped ContDiff

variable {I κ X E F : Type*} [Fintype I] [MetricSpace X] [CompactSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {a : ComplexCover I κ X} {ι : E →L[ℝ] F} {r : Realization X F}

def smoothSubspace (a : ComplexCover I κ X) (ev : X → E →L[ℝ] ℝ) : Submodule ℝ E where
  carrier := {u : E | a.SmoothScalar (fun x => ev x u)}
  zero_mem' := by
    intro i
    simp only [map_zero]
    exact contDiffOn_const
  add_mem' := by
    intro u v hu hv i
    simp only [map_add]
    exact (hu i).add (hv i)
  smul_mem' := by
    intro k u hu i
    simp only [map_smul]
    exact (contDiffOn_const (c := k)).smul (hu i)

variable (lip : ∀ i, ChartBiLip (a.e i))

include lip in
theorem weak_smooth_dense [CompleteSpace F] (r : Realization X F) :
    Dense (a.smoothSubspace r.ev : Set F) := by
  apply a.dense_of_orbits r.ev (fun _ => r.continuous_ev.clm_apply continuous_const) r.sep
  intro i y t u
  have h := t.lipschitz (lip i)
  let v := fun b => r.equiv.symm (pull r.pos (h b).choose_spec.self_of_nhds (r.equiv u))
  have eq (b x) : r.ev x (v b) = r.ev (t.σ b x) u := r.ev_symm x _
  exact ⟨v,r.continuous_pull (g := fun b => t.σ b) continuous_const t.continuous h eq,eq⟩

namespace Coordinates
variable [Fintype κ] (c : Coordinates a ι r)
include c lip

theorem strong_smooth_dense [CompleteSpace E] :
    Dense (a.smoothSubspace (fun x => (r.ev x).comp ι) : Set E) := by
  apply a.dense_of_orbits (fun x => (r.ev x).comp ι)
    (fun v => r.continuous_ev.clm_apply (continuous_const (y := ι v)))
    (fun _ _ h => c.injective (r.sep _ _ h))
  intro i y t u
  obtain ⟨v,hv,e⟩ := c.pull_action (σ := fun b => t.σ b) t.continuous
    (smoothAction_translation t) (t.lipschitz (lip i))
  exact ⟨fun b => v (b,u), hv.curry_left (y := u), fun b => e (b,u)⟩

/-- A smooth weak coordinate and its strong lift agree at every point. -/
theorem smooth_mem_range {v : F} (h : v ∈ a.smoothSubspace r.ev) : v ∈ range ι := by
  let j := c.pieces.ofChartBiLip (f := fun x => r.ev x v) lip r.pos r.lt
    (fun i => (h i).of_le (by simp))
  refine ⟨c.equiv.symm j, r.sep _ _ fun x => ?_⟩
  rw [← c.ev, c.equiv.apply_symm_apply]
  rfl

theorem denseRange [CompleteSpace F] : DenseRange ι :=
  (weak_smooth_dense lip r).mono fun _ hu => c.smooth_mem_range lip hu

end Coordinates
end Kahler.ComplexCover

