module

public import Kahler.LocalKahler
public import Kahler.NormalizedMetric
public import Kahler.MetricShift

/-! # The scalar potential of a specified metric on the original atlas -/
@[expose] public section
namespace PCF.Flow
open Kahler MeasureTheory Set
open scoped ContDiff

variable {X κ : Type*} [MetricSpace X] [CompactSpace X] [ConnectedSpace X]
  [MeasurableSpace X] [BorelSpace X] {n : ℕ} {a : ComplexCover (Fin n) κ X}
  {G H : a.Form} {h : G.LocallyKahler} {ν : Measure (Fin n → ℂ)} [ν.IsAddHaarMeasure]

/-- Equality on all original charts, even those omitted from the finite subcover. -/
def HasMetric (G H : a.Form) (φ : X → ℝ) : Prop :=
  ∀ i y, y ∈ (a.e i).source → G.coeff i y + a.hessian φ i y = H.coeff i y

omit [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X] in
theorem HasMetric.shift {φ : X → ℝ} (p : HasMetric G H φ) (k : ℝ) :
    HasMetric G H (fun x => φ x - k) := by
  intro i y hy
  rw [a.hessian_sub_const, p i y hy]

/-- At a fixed energy level the initial metric determines the initial scalar. -/
theorem HasMetric.eq_of_level {φ ψ : X → ℝ} (p : HasMetric G H φ) (q : HasMetric G H ψ)
    {u v : h.atlas.Potential} (r : h.potential.Represents u φ) (s : h.potential.Represents v ψ)
    (eq : h.potential.aubinMabuchi ν u φ = h.potential.aubinMabuchi ν v ψ) : φ = ψ := by
  apply r.eq_of_metric_eq_of_aubinMabuchi_eq ν s _ eq
  intro i y hy
  rw [h.represented_metric r hy, h.represented_metric s hy, p _ _ (h.mem hy), q _ _ (h.mem hy)]

end PCF.Flow
