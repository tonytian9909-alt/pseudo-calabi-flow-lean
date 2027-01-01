module

public import Kahler.MongeAmpere.MongeAmpere
public import Kahler.Pluripotential.EnvelopeSequence
import Kahler.WeakSupport
import Mathlib.Topology.Algebra.IsUniformGroup.Basic

/-! # Full mass and concentration on the coincidence set

The uniform approximation is simultaneous in the obstacle and its
envelope. On each strict sublevel of their difference the exponential
density tends uniformly to zero. No contact-set identity is assumed.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential.AffineMA
open Set Filter MeasureTheory

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [MetricSpace M]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {a : ComplexCover ι κ M} {b : a.Potential}
  (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
  (solve : b.AffineMA)
  {θ : κ → (ι → ℂ) → Matrix ι ι ℂ} {f u : M → ℝ}

include solve

omit [Fintype κ] [MeasurableSpace M] [BorelSpace M] in
theorem approximate_psh (hu : b.ContinuousPSH u) :
    ∃ (v : ℕ → a.Potential) (ψ : ℕ → M → ℝ),
      (∀ n, a.SmoothScalar (ψ n)) ∧ (∀ n, b.Represents (v n) (ψ n)) ∧
      TendstoUniformly ψ u atTop := by
  obtain ⟨_,_,v,ψ,_,s,rep,lim,_⟩ := solve.envelope_sequence hu.continuous
  rw [hu.envelope_eq] at lim
  exact ⟨v,ψ,s,rep,lim⟩

theorem ma_limit (eq : ∀ i y, y ∈ (a.e i).source → b.metric i y = θ i y)
    (hu : b.ContinuousPSH u) : b.IsMALimit ν u (a.mongeAmpere ν θ u) := by
  obtain ⟨_,_,_,rep,lim⟩ := solve.approximate_psh hu
  obtain ⟨μ,h,_⟩ := b.exists_ma_limit ν rep lim
  rw [h.mongeAmpere_eq eq]
  exact h

theorem envelope_supported (eq : ∀ i y, y ∈ (a.e i).source → b.metric i y = θ i y)
    (cf : Continuous f) :
    a.mongeAmpere ν θ (b.envelope f) =
      (a.mongeAmpere ν θ (b.envelope f)).restrict {x | b.envelope f x = f x} := by
  obtain ⟨g,β,v,ψ,_,_,rep,lim,gl,bl,eqn⟩ := solve.envelope_sequence cf
  obtain ⟨μ,h,_⟩ := b.exists_ma_limit ν rep lim
  let := h.finite
  let := b.volume_finite ν
  rw [h.mongeAmpere_eq eq]
  apply weak_support_of_penalty (μ := b.volume ν) (η := fun n => (v n).volume ν)
    (fun n => (v n).volume_finite ν) (solve.envelope_continuous cf) cf
    (b.envelope_le cf) (lim.sub gl) bl _ (h.tendsto rep lim)
  intro n
  rw [b.volume_ratio ν (v n)]
  simp only [eqn, Pi.sub_apply]

end Kahler.ComplexCover.Potential.AffineMA
