module

public import Kahler.HolderSpaces.JetPullback
public import Kahler.HolderSpaces.JetCoordinates
public import Kahler.ScalarPullback

/-! # Pullbacks in equivalent coordinates

A smooth family of spatial maps acts jointly continuously in the
strong coordinates. Invertibility is only needed for the equivalence
obtained from `scalarPullback`.
-/
@[expose] public section
namespace Kahler.ComplexCover.Coordinates
open Little Filter
open scoped Topology NNReal

variable {I κ X P E F : Type*} [Fintype I] [Fintype κ] [MetricSpace X] [CompactSpace X]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {a : ComplexCover I κ X}
  {ι : E →L[ℝ] F} {r : Realization X F} (c : Coordinates a ι r)
  {σ : P → X → X} (ct : Continuous (fun p : P × X => σ p.1 p.2)) (sm : a.SmoothAction σ)
  (lip : ∀ p, ∃ K : ℝ≥0, ∀ᶠ q in 𝓝 p, LipschitzWith K (σ q))

include c ct sm lip

theorem pull_action :
    ∃ v : P × E → E, Continuous v ∧
      ∀ p x, r.ev x (ι (v p)) = r.ev (σ p.1 x) (ι p.2) := by
  let g (p : P × E) := σ p.1
  let w (p : P × E) := c.equiv p.2
  have cg : Continuous (fun q : (P × E) × X => g q.1 q.2) :=
    ct.comp (continuous_fst.fst.prodMk continuous_snd)
  have lg (p : P × E) : ∃ K : ℝ≥0, ∀ᶠ q in 𝓝 p, LipschitzWith K (g q) := by
    obtain ⟨K,h⟩ := lip p.1
    exact ⟨K, continuousAt_fst.eventually h⟩
  have sg : a.SmoothAction g := sm.reparam (ρ := @Prod.fst P E) contDiff_fst
  have cw : Continuous w := c.equiv.continuous.comp continuous_snd
  obtain ⟨u,hu,e⟩ := c.pieces.pull_family (u := w) (σ := g) r.pos r.lt cg sg cw lg
  refine ⟨c.equiv.symm ∘ u, c.equiv.symm.continuous.comp hu, fun p x => ?_⟩
  rw [← c.ev, Function.comp_apply, c.equiv.apply_symm_apply]
  exact (e p x).trans (c.ev p.2 (σ p.1 x))

theorem continuous_action {v : P × E → E}
    (e : ∀ p x, r.ev x (ι (v p)) = r.ev (σ p.1 x) (ι p.2)) : Continuous v := by
  obtain ⟨u,hu,h⟩ := c.pull_action ct sm lip
  exact hu.congr fun p => c.injective (r.sep _ _ (fun x => (h p x).trans (e p x).symm))

theorem stable_action (p : P) (τ : X ≃ X) (eq : ⇑τ = σ p) :
    StableUnder (fun x => (r.ev x).comp ι) τ := by
  obtain ⟨u,_,h⟩ := c.pull_action ct sm lip
  intro v
  exact ⟨u (p,v), fun x => by rw [eq]; exact h (p,v) x⟩

end Kahler.ComplexCover.Coordinates
