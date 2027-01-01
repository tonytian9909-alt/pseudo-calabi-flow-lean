module

public import Kahler.ComplexCover
public import Kahler.CompactIntegral
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Parameter-dependent functions in open charts

These tests apply to any real parameter. They require no moving
volume, metric, or evolution equation.
-/
@[expose] public section
namespace Kahler.ComplexCover
open Filter Set TimeIntegral
open scoped Topology

variable {ι κ M : Type*} [Fintype ι] [TopologicalSpace M] {I : Set ℝ} {φ : ℝ → M → ℝ}

/-- Descend continuity on any time set, including endpoints. -/
theorem time_continuousOn (a : ComplexCover ι κ M)
    (h : ∀ i, ContinuousOn (Function.uncurry fun r y => φ r (a.e i y))
      (I ×ˢ (a.e i).source)) :
    ContinuousOn (Function.uncurry φ) (I ×ˢ univ) := by
  rintro ⟨t,x⟩ ⟨ht,_⟩
  obtain ⟨i, hi⟩ := a.covers x
  let e := a.e i
  have hc : ContinuousOn (fun p : ℝ × M => (p.1,e.symm p.2)) (I ×ˢ e.target) :=
    continuousOn_fst.prodMk (e.symm.continuousOn.comp continuousOn_snd fun _ hp => hp.2)
  have d : ContinuousOn (Function.uncurry φ) (I ×ˢ e.target) := by
    refine ((h i).comp hc (fun _ hp => ⟨hp.1,e.map_target hp.2⟩)).congr ?_
    intro p hp
    change φ p.1 p.2 = φ p.1 (e (e.symm p.2))
    rw [e.right_inv hp.2]
  refine (d (t,x) ⟨ht,hi⟩).mono_of_mem_nhdsWithin ?_
  have near : ∀ᶠ p : ℝ × M in 𝓝 (t,x), p.2 ∈ e.target :=
    continuousAt_snd.eventually (e.open_target.mem_nhds hi)
  filter_upwards [self_mem_nhdsWithin, near.filter_mono nhdsWithin_le_nhds]
    with p hp h' using ⟨hp.1,h'⟩

/-- Joint C¹ on the interiors gives the value and speed continuity and
the time differentiability needed for differentiating a spatial integral. -/
theorem time_regular (a : ComplexCover ι κ M)
    (h : ∀ i, ContDiffOn ℝ 1 (Function.uncurry fun r y => φ r (a.e i y))
      (interior I ×ˢ (a.e i).source)) :
    ContinuousOn (Function.uncurry φ) (interior I ×ˢ univ) ∧
    ContinuousOn (Function.uncurry (speed φ)) (interior I ×ˢ univ) ∧
    ∀ r ∈ interior I, ∀ x, DifferentiableAt ℝ (fun j => φ j x) r := by
  have ho (i : κ) : IsOpen (interior I ×ˢ (a.e i).source) :=
    isOpen_interior.prod (a.e i).open_source
  have d (i : κ) (p : ℝ × (ι → ℂ)) (hp : p ∈ interior I ×ˢ (a.e i).source) :
      HasDerivAt (fun r => φ r (a.e i p.2))
        (fderiv ℝ (Function.uncurry fun r y => φ r (a.e i y)) p (1,0)) p.1 := by
    have hd := (((h i).contDiffAt ((ho i).mem_nhds hp)).differentiableAt one_ne_zero).hasFDerivAt
    have dt := hd.comp_hasDerivAt p.1 ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2))
    exact dt
  refine ⟨a.time_continuousOn (fun i => (h i).continuousOn), a.time_continuousOn ?_, ?_⟩
  · intro i
    exact (((h i).continuousOn_fderiv_of_isOpen (ho i) le_rfl).clm_apply
      (continuousOn_const (c := (1,0)))).congr fun p hp => (d i p hp).deriv
  · intro r hr x
    simpa only [point_eq] using
      (d (a.index x) (r,a.point x) ⟨hr,a.point_mem x⟩).differentiableAt

end Kahler.ComplexCover
