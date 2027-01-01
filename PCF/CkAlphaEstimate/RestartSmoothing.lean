module

public import PCF.CkAlphaEstimate.CompactRestart
public import PCF.Continuation.CoverAnalysis
public import PCF.CkAlphaEstimate.HigherNorm
import Mathlib.Tactic.Linarith

/-! # Interior estimates using the actual PCF coordinate changes

The normalized pressure and evaluation maps are taken from the short-time
problem. Both estimates use a single common lag from the very same
compact enclosure used for continuation.
-/
@[expose] public section
namespace PCF.Flow.CoverModel.Analysis
open Kahler Spatial MeasureTheory Set PCF.ParabolicTheory.Higher

variable {H X κ E F Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] [Nonempty X] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ν : Measure (Fin n → ℂ)} [haar : ν.IsAddHaarMeasure]
  {P : PCF.ParabolicTheory.Poisson E Y} {ι : E →L[ℝ] F} {log : E → F}
  {c : CoverModel H a ν (P.evolution ι log)}

theorem restart_smoothing (r : c.Analysis) (w : a.UnitAtlas)
    (B A ε : ℝ) (he : 0 < ε) :
    ∃ δ ∈ Ioc (0:ℝ) ε, ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ φ I, c.model.Solution φ I → ∀ t, Icc (t-δ) t ⊆ I →
        (∀ x, |c.model.F (φ (t-δ)) x| ≤ B) → r.norms.potential r.norms.α (φ (t-δ)) ≤ A →
        ballNorm (a.localScalar (c.model.potential (φ t))) k ≤ C ∧
        OnBalls (a.localScalar (c.model.flowSpeed (φ t))) ∧
        ballNorm (a.localScalar (c.model.flowSpeed (φ t))) k ≤ C := by
  have tr (i : κ) (y : Fin n → ℂ) (hy : y ∈ Metric.closedBall 0 1) :
      (P.evolution ι log).Translates (fun z => c.ev (a.e i z)) y := by
    obtain ⟨R,e⟩ := r.geometry.translations i y (w.inside i hy)
    exact ⟨R.pullback,e⟩
  have loc := r.data.realization.localInputs r.theory.ready c.smooth_local
  have h := r.data.realization.restart_bounds (N := r.norms) (a := a)
    r.theory loc r.enclosure tr B A ε he
  exact h

/-- A solution on a half-open interval is evaluated at the end of a
closed subinterval entirely to its left. No time to the right is used. -/
theorem higher_by_restart (r : c.Analysis) (w : a.UnitAtlas) :
    ContinuationEstimates.External.InteriorSmoothing c.model.criterionEquation r.norms (chartSize c.family) := by
  intro B A L ε _ he k
  obtain ⟨δ,hδ,bounds⟩ := r.restart_smoothing w B A ε he
  obtain ⟨C,_,bd⟩ := bounds k
  refine ⟨C,?_⟩
  intro φ I sol s sub hf ha t ht
  have start : t-δ ∈ Ico s (s+L) :=
    ⟨by linarith only [ht.1,hδ.2],(sub_lt_self t hδ.1).trans ht.2⟩
  have segment : Icc (t-δ) t ⊆ Ico s (s+L) :=
    fun _ hx => ⟨start.1.trans hx.1,hx.2.trans_lt ht.2⟩
  exact (bd φ I sol t (segment.trans sub) (hf _ start) (ha _ start)).1

end PCF.Flow.CoverModel.Analysis
