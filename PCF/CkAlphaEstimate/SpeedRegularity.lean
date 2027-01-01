module

public import PCF.CkAlphaEstimate.SpeedRegularityWindow
public import PCF.CkAlphaEstimate.RestartSmoothing
public import PCF.Stability.LimitRecovery
import PCF.Dissipation.CoverStationary
import Mathlib.Tactic.Linarith

/-! # Speed bounds on the representatives used for convergence

All constants are fixed before the choice of the trajectory, chart
and evaluation time. The first half of the waiting time supplies the
potential bound, the second half the velocity estimate.
-/
@[expose] public section
namespace PCF.Flow.CoverModel.Analysis
open Kahler Spatial MeasureTheory Set PCF.ParabolicTheory.Higher PCF.Flow.ParabolicTheory

variable {H X κ E F Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] [Nonempty X] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ν : Measure (Fin n → ℂ)} [haar : ν.IsAddHaarMeasure]
  {P : PCF.ParabolicTheory.Poisson E Y} {ι : E →L[ℝ] F} {log : E → F}
  {c : CoverModel H a ν (P.evolution ι log)}

theorem speed_regular (r : c.Analysis) (atlas : a.UnitAtlas)
    (tr : LCMA.TraceEstimate c.model.toFamily)
    (U : Set H) (h : c.model.FBound U) (τ : ℝ) (ht : 0 < τ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ interiorStates c.model U τ,
      OnBalls (a.localScalar (c.model.flowSpeed h)) ∧
      ballNorm (a.localScalar (c.model.flowSpeed h)) k ≤ C := by
  obtain ⟨B,hB,density⟩ := h
  obtain ⟨ω,hω,near⟩ := c.model.toPressure.modulus tr hB density
  obtain ⟨η,hη,c2⟩ := r.criterion.analysis.interior B hB
  obtain ⟨A,bound⟩ := c2 ω hω (2*τ) (τ/2) (by positivity) (half_pos ht)
  obtain ⟨δ,hδ,est⟩ := r.restart_smoothing atlas B A (τ/2) (half_pos ht)
  obtain ⟨C,hC,bd⟩ := est k
  refine ⟨C,hC,?_⟩
  rintro _ ⟨φ,I,s,t,sol,hw,sub,into,rfl⟩
  have hf (z) (hz : z ∈ Ico s (s+2*τ)) := density _ (into hz)
  have start : t-δ ∈ Ico (s+τ/2) (s+2*τ) :=
    ⟨by linarith only [hw.1,hδ.2],(sub_lt_self t hδ.1).trans hw.2⟩
  have left := (le_add_of_nonneg_right (half_pos ht).le).trans start.1
  have seg : Icc (t-δ) t ⊆ Ico s (s+2*τ) :=
    fun _ hx => ⟨left.trans hx.1,hx.2.trans_lt hw.2⟩
  have cap := bound φ I sol s sub hf (fun _ hz => near η hη _ (into hz)) _ start
  exact (bd φ I sol t (seg.trans sub) (hf _ ⟨left,start.2⟩) cap).2

end PCF.Flow.CoverModel.Analysis
