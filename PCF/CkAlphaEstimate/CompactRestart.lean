module

public import PCF.CkAlphaEstimate.ChartSmoothing
public import PCF.ShortTime.LocalCauchy
public import PCF.Dissipation.CoverEnergyVariation
public import Kahler.MetricBallNorm
import Mathlib.Tactic.Linarith

/-! # Quantitative smoothing from a single restart slice

The compact set comes from the same second-order enclosure as the
continuation criterion. The observed endpoint can be the last time
of the given solution. No higher norm enters the choice of the lag.
-/
@[expose] public section
namespace PCF.Flow.ParabolicTheory.Realization
open Set Metric Kahler Spatial PCF.ParabolicTheory

variable {H X E F κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [MetricSpace X] [Finite κ]
  {m : Model H X} {G : Operator E F} {N : ContinuationEstimates.Norms H m.n}
  {n : ℕ} {a : ComplexCover (Fin n) κ X} (r : Realization m G)

/-- One strictly positive lag works for all orders, and the constant
for each order is independent of the total duration of the trajectory. -/
theorem restart_bounds (th : G.Theory) (loc : LocalInputs m) (enc : r.Enclosed N)
    (tr : ∀ i, ∀ y ∈ closedBall 0 1, G.Translates (fun z => r.ev (a.e i z)) y)
    (B A ε : ℝ) (he : 0 < ε) :
    ∃ δ ∈ Ioc (0:ℝ) ε, ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ φ I, m.Solution φ I → ∀ t, Icc (t-δ) t ⊆ I →
        (∀ x, |m.F (φ (t-δ)) x| ≤ B) → N.potential N.α (φ (t-δ)) ≤ A →
        ballNorm (a.localScalar (m.potential (φ t))) k ≤ C ∧
        OnBalls (a.localScalar (m.flowSpeed (φ t))) ∧
        ballNorm (a.localScalar (m.flowSpeed (φ t))) k ≤ C := by
  obtain ⟨K,hk,sub,cap⟩ := enc B A
  obtain ⟨T,hT,smooth⟩ := th.chart_smoothing hk sub (fun i z => r.ev (a.e i z)) tr
  let δ := min ε (T/2)
  have hd : 0 < δ := lt_min he (half_pos hT)
  have before : δ < T := (min_le_right _ _).trans_lt (half_lt_self hT)
  refine ⟨δ,⟨hd,min_le_left _ _⟩,fun k => ?_⟩
  obtain ⟨C,hC,bd⟩ := smooth δ ⟨hd,before⟩ k
  refine ⟨C,hC,?_⟩
  intro φ I sol t segment hf ha
  have onSeg := r.lift_on (uniqueDiffOn_Icc (sub_lt_self t hd)) (loc.restrict sol segment)
  have maps : MapsTo (t-δ + ·) (Icc 0 δ) (Icc (t-δ) t) := by
    intro s hs
    exact ⟨le_add_of_nonneg_right hs.1,by linarith only [hs.2]⟩
  have result := bd _ (by simpa only [add_zero, Function.comp_apply] using cap _ hf ha)
    (onSeg.translate maps)
  have pot : (fun i z => r.ev (a.e i z) (G.ι (r.coord (φ t)))) =
      a.localScalar (m.potential (φ t)) := funext fun _ => funext fun _ => r.potential _ _
  have vel : (fun i z => r.ev (a.e i z) (G.velocity (r.coord (φ t)))) =
      a.localScalar (m.flowSpeed (φ t)) := funext fun _ => funext fun _ => r.velocity _ _
  simpa only [sub_add_cancel,Function.comp_apply,pot,vel] using result

end PCF.Flow.ParabolicTheory.Realization
