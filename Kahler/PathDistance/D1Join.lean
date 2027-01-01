module

public import Kahler.PathDistance.D1Splice
public import Kahler.PathDistance.D1Infimum

/-! # Smooth and piecewise smooth Darvas distances

Flattening each piece at its ends makes a smooth join possible
with exactly the same length. Thus every finite chain between
admissible endpoints is realized by a single smooth curve.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MeasureTheory Set

variable {I κ X : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [MetricSpace X]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover I κ X} {b : a.Potential} {ν : Measure (I → ℂ)} [ν.IsAddHaarMeasure]
  {f g h : X → ℝ} {r s : ℝ}

theorem darvasEdge.reverse (e : b.darvasEdge ν f g r) : b.darvasEdge ν g f r := by
  obtain ⟨p,rfl,rfl,rfl⟩ := e
  exact p.reverse

theorem darvasEdge.append (e : b.darvasEdge ν f g r) (d : b.darvasEdge ν g h s) :
    b.darvasEdge ν f h (r+s) := by
  obtain ⟨p,start,m₁,rfl⟩ := e
  obtain ⟨q,m₂,finish,rfl⟩ := d
  obtain ⟨p',s₁,t₁,l₁,_,hp⟩ := p.flat
  obtain ⟨q',s₂,t₂,l₂,hq,_⟩ := q.flat
  obtain ⟨z,s,t,len⟩ := p'.splice q' ((t₁.trans m₁).trans (s₂.trans m₂).symm) hp hq
  exact ⟨z,s.trans (s₁.trans start),t.trans (t₂.trans finish),len.trans (congrArg₂ (· + ·) l₁ l₂)⟩

/-- A reflexive chain may start at an arbitrary function. A genuine
curve is only needed for that case once admissibility is known. -/
private theorem eq_or_edge (chain : Chain (b.darvasEdge ν) f g r) :
    (f = g ∧ r = 0) ∨ b.darvasEdge ν f g r := by
  induction chain with
  | refl => exact .inl ⟨rfl,rfl⟩
  | edge _ e => exact .inr e
  | reverse _ ih => exact ih.imp (fun h => ⟨h.1.symm,h.2⟩) darvasEdge.reverse
  | append _ _ ih jh =>
    rcases ih with ⟨rfl,rfl⟩|e
    · rwa [zero_add]
    rcases jh with ⟨rfl,rfl⟩|d
    · rw [add_zero]
      exact .inr e
    exact .inr (e.append d)

theorem darvasEdge_of_chain (hf : b.DarvasPoint f) (chain : Chain (b.darvasEdge ν) f g r) :
    b.darvasEdge ν f g r := by
  rcases eq_or_edge chain with ⟨rfl,rfl⟩|e
  · obtain ⟨p,start,finish,vel⟩ := b.darvas_affine ν hf hf
    exact ⟨p,start,finish,le_antisymm (p.length_le fun t ht x => by simp [vel t ht]) p.nonneg⟩
  exact e

theorem smoothDistance_eq (b : a.Potential) (ν : Measure (I → ℂ)) [ν.IsAddHaarMeasure]
    (hf : b.DarvasPoint f) (hg : b.DarvasPoint g) :
    b.smoothDistance ν f g = b.darvasDistance ν f g :=
  le_antisymm (le_csInf (b.darvas_linked ν hf hg) fun _ chain =>
    b.smoothDistance_le ν (darvasEdge_of_chain hf chain)) (b.darvas_le_smoothDistance ν hf hg)

end Kahler.ComplexCover.Potential
