module

public import Kahler.PotentialCharts
public import PCF.W1pEstimate.Static.TraceFlux
import Mathlib.Tactic.NormNum

/-! # The three Green identities for the inverse trace

All tests use the same atlas and the same observable u = exp(H) T.
The mixed cofactor acts on exp(H), so the ordinary scalar chain rule
already includes the weight and its gradient. Frame changes transfer
only the pointwise contractions. The integrations use fixed charts.
-/
@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.Static.Trace
open Kahler MeasureTheory Measure

variable {M E V κ : Type*} [MeasurableSpace M] [MetricSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [MeasurableSpace V] [Fintype κ] {n : ℕ}
  {μ : Measure M} {ν : Measure V} {s : M → NormalPair (Fin n) E}

def observable (s : M → NormalPair (Fin n) E) (p l : ℝ) : M → ℝ :=
  (fun x => weightAt (s x) p l) * (fun x => traceAt (s x))

/-- For each flux give C² regularity of its scalar, transformation
of the relevant derivatives and compatibility of cutoff derivatives.
The Laplacians and the pairings against u are conclusions. -/
structure ChartTests (a : PotentialAtlas κ μ ν s) (p l : ℝ) : Prop where
  u : a.Test .ordinary (observable s p l) (observable s p l)
    (fun x => weighted (s x) p l) (fun x => weighted (s x) p l)
  F : a.Test .ordinary (fun x => ((s x).F (s x).x).re) (observable s p l)
    (fun x => (s x).F) (fun x => weighted (s x) p l)
  exp : a.Test .mixed (fun x => weightAt (s x) p l) (observable s p l)
    (fun x y => Complex.exp (exponent (s x) p l y)) (fun x => weighted (s x) p l)

variable [CompactSpace M] [BorelSpace M] [IsFiniteMeasure μ]
  [BorelSpace V] [FiniteDimensional ℝ V] [IsAddHaarMeasure ν]
  {a : PotentialAtlas κ μ ν s} {p l : ℝ}

/-- The ordinary and mixed cofactor divergences give all three
integrations by parts in (4.13)–(4.16) on one spatial slice. -/
theorem FrameTests.of_charts
    (c : FrameContinuity p l (fun x => weightAt (s x) p l) (fun x => traceAt (s x))
      (fun x => frame (s x) p l))
    (h : ChartTests a p l) :
    FrameTests μ p l (fun x => weightAt (s x) p l) (fun x => traceAt (s x))
      (fun x => frame (s x) p l) := by
  have obs (i : κ) := (h.u.smooth i).of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)
  have cu : Continuous (observable s p l) := c.cw.mul c.ct
  exact {
    toFrameContinuity := c
    greenU := h.u.green obs (fun x => flux_u (s x) p l) cu c.cl c.cx
    greenF := h.F.green obs (fun x => flux_F (s x) p l) cu c.cf c.cj
    greenH := h.exp.green obs (fun x => flux_exp (s x) p l) cu
      (c.cw.mul (c.cΛ.add c.ca)) (c.cw.mul c.cz) }

end PCF.ContinuationEstimates.Static.Trace
