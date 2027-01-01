module

public import Kahler.MovingSliceContinuity

/-! # Closing moving Poincaré and Sobolev estimates under approximation

A test is fixed before passage to the limit. The moment threshold for
the approximants is strictly larger than the target bound. In particular
the exponent and constant do not depend on the approximating sequence.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Set

variable {X H Z : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν] [TopologicalSpace Z]

/-- Transfer a closed conclusion from a dense set on a larger sublevel.
The boundary of the smaller sublevel need not meet the dense set. -/
theorem closed_on_dense_sublevel {D S : Set Z} {m : Z → ℝ} (dense : Dense D)
    (hm : Continuous m) (closed : IsClosed S) {B B' : ℝ} (gap : B < B')
    (bound : ∀ z ∈ D, m z ≤ B' → z ∈ S) {x : Z} (hx : m x ≤ B) : x ∈ S := by
  have full : D ⊆ S ∪ {y | B' ≤ m y} := fun z hz =>
    (le_total (m z) B').imp (bound z hz) id
  exact (closure_minimal full (closed.union (isClosed_le continuous_const hm))
    (dense x)).resolve_right (not_le.mpr (hx.trans_lt gap))

namespace MovingSlice

/-- The parameter space can keep track of local representatives in addition
to a scalar field. Its map to the index set only needs to be surjective. -/
structure Approximation (a : H → MovingSlice ν) (e : Z → H) (S : Set H) : Prop where
  onto : Function.Surjective e
  dense : Dense (e ⁻¹' S)
  domain : ∀ i j, (a i).domain = (a j).domain
  density : Continuous (fun z : Z × X => (a (e z.1)).F z.2)
  grad : ∀ i f, f ∈ (a i).domain → Continuous (fun z : Z × X => (a (e z.1)).grad f z.2)

namespace Approximation
variable {a : H → MovingSlice ν} {e : Z → H} {S : Set H} (d : Approximation a e S)
  {p B B' C χ : ℝ}
include d

theorem poincare (gap : B < B')
    (est : ∀ i ∈ S, (a i).densityMoment p ≤ B' → (a i).Poincare C)
    (i : H) (hi : (a i).densityMoment p ≤ B) : (a i).Poincare C := by
  obtain ⟨z,rfl⟩ := d.onto i
  intro f hf
  have g := d.grad _ f hf.1
  refine closed_on_dense_sublevel d.dense (continuous_densityMoment (a ∘ e) d.density p)
    (isClosed_poincare (a ∘ e) d.density hf.2.1 g C) gap ?_ (x := z) hi
  intro w hw h
  exact est _ hw h f ⟨(d.domain _ _).subset hf.1,hf.2.1,integrable_grad_sq (a ∘ e) g w⟩

theorem sobolev (gap : B < B') (hχ : 1 < χ)
    (est : ∀ i ∈ S, (a i).densityMoment p ≤ B' → (a i).Sobolev χ C)
    (i : H) (hi : (a i).densityMoment p ≤ B) : (a i).Sobolev χ C := by
  obtain ⟨z,rfl⟩ := d.onto i
  intro f hf
  have g := d.grad _ f hf.1
  refine closed_on_dense_sublevel d.dense (continuous_densityMoment (a ∘ e) d.density p)
    (isClosed_sobolev (a ∘ e) d.density hf.2.1 g hχ C) gap ?_ (x := z) hi
  intro w hw h
  exact est _ hw h f ⟨(d.domain _ _).subset hf.1,hf.2.1,integrable_grad_sq (a ∘ e) g w⟩

theorem uniform_poincare (h : UniformMovingPoincare (S.domRestrict a)) :
    UniformMovingPoincare a := by
  intro p B hp hB
  obtain ⟨C,pos,cap⟩ := h p (B+B) hp (add_pos hB hB)
  exact ⟨C,pos,d.poincare (lt_add_of_pos_right B hB) (fun i hi => cap ⟨i,hi⟩)⟩

theorem uniform_sobolev {n : ℕ} (h : UniformMovingSobolev n (S.domRestrict a)) :
    UniformMovingSobolev n a := by
  refine ⟨h.1,fun p B hp hB => ?_⟩
  obtain ⟨χ,C,hχ,pos,range,cap⟩ := h.2 p (B+B) hp (add_pos hB hB)
  exact ⟨χ,C,hχ,pos,range,d.sobolev (lt_add_of_pos_right B hB) hχ (fun i hi => cap ⟨i,hi⟩)⟩

end Approximation
end MovingSlice
end Kahler
