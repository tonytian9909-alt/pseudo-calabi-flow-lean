module

public import Kahler.MongeAmpere.MongeAmpereLimit
public import Kahler.MetricRepresentative

/-! # The Monge–Ampère measure determined by a background form

Define the measure in geometric volume units. The set of possible
limits is a singleton on the domain of uniform approximation. Its
supremum extends the operator by zero outside that domain. All uses of
this definition on continuous psh functions prove existence first.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover
open Set MeasureTheory

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [MetricSpace M]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M] {a : ComplexCover ι κ M}
  {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure] {b k : a.Potential}
  {θ : κ → (ι → ℂ) → Matrix ι ι ℂ} {f : M → ℝ} {μ : Measure M}

omit [CompactSpace M] in
theorem Potential.IsMALimit.rebase (h : b.IsMALimit ν f μ)
    (eq : ∀ i y, y ∈ (a.e i).source → b.metric i y = k.metric i y) :
    k.IsMALimit ν f μ := by
  obtain ⟨v,ψ,rep,t,weak⟩ := h.witness
  choose u r same using fun n => (rep n).rebase_volume ν eq
  refine ⟨h.finite,u,ψ,r,t,fun g => ?_⟩
  simp only [same]
  exact weak g

def mongeAmpere (a : ComplexCover ι κ M) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
    (θ : κ → (ι → ℂ) → Matrix ι ι ℂ) (f : M → ℝ) : Measure M :=
  sSup {m | ∃ k : a.Potential,
    (∀ i y, y ∈ (a.e i).source → k.metric i y = θ i y) ∧ k.IsMALimit ν f m}

theorem Potential.IsMALimit.mongeAmpere_eq (h : b.IsMALimit ν f μ)
    (eq : ∀ i y, y ∈ (a.e i).source → b.metric i y = θ i y) :
    a.mongeAmpere ν θ f = μ := by
  have e : {m | ∃ k : a.Potential,
      (∀ i y, y ∈ (a.e i).source → k.metric i y = θ i y) ∧ k.IsMALimit ν f m} = {μ} := by
    ext m
    constructor
    · rintro ⟨k,kθ,hk⟩
      exact hk.unique (h.rebase (fun i y hy => (eq i y hy).trans (kθ i y hy).symm))
    · rintro (rfl : m = μ)
      exact ⟨b,eq,h⟩
  rw [mongeAmpere,e,csSup_singleton]

theorem Potential.Represents.mongeAmpere_eq (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
    {v : a.Potential} (h : b.Represents v f) :
    a.mongeAmpere ν b.metric f = v.volume ν :=
  (h.isMALimit ν).mongeAmpere_eq (fun _ _ _ => rfl)

end Kahler.ComplexCover
