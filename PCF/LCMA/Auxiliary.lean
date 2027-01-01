module

public import PCF.LCMA.ShiftedCover
public import PCF.LCMA.TraceBarrier
public import PCF.LCMA.TraceOne
public import PCF.LCMA.Metric
import Mathlib.Tactic.Positivity

/-! # From the auxiliary metric to the classical trace resolvent

The auxiliary equation is a single implicit potential step. Its
solvability and the lower metric comparison in (2.9b) are separate
from the oscillation estimate. All three are purely spatial.
-/
@[expose] public section
noncomputable section
namespace PCF.LCMA
open Kahler ComplexCover MeasureTheory

variable {ι κ X H : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X]
  {a : ComplexCover ι κ X} {b : a.Potential}

variable [Fintype κ] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

include w ν in
/-- Claim 4.7 requires neither oscillation decay for the second
resolvent nor existence of the classical trace solution. -/
theorem trace_bounds {d : Family H X} {p : H → b.SameClass}
    (aux : Fintype.card ι ≠ 1 → ∀ h, ImplicitSolvableAt (p h))
    (hn : 0 < Fintype.card ι) (osc : PotentialOscillation b)
    (density : ∀ h, b.ratio (p h).val = d.F h)
    (trace : ∀ h x, Wedge.trace (b.frame (p h).val x).w = d.trace h x) :
    UniformTrace d p := by
  have lower (h : H) {t : ℝ} (ht : 0 < t) {z : X → ℝ} (hz : a.Twice z)
      (eq : ∀ x, t⁻¹ * z x - Real.exp (d.F h x) * (p h).val.laplacian z x =
        Real.exp (d.F h x) * d.trace h x) : ∀ x, 0 ≤ z x := by
    refine Shifted.nonneg (g := (p h).val) (ρ := fun y => Real.exp (d.F h y)) w ν
      (inv_pos.mpr ht) (fun _ => Real.exp_pos _) hz (fun y => ?_)
    rw [eq, ← trace]
    exact (mul_pos (Real.exp_pos _) (b.frame_trace_pos _ hn y)).le
  intro B hB
  by_cases one : Fintype.card ι = 1
  · refine ⟨1/2,1,by norm_num,by norm_num,zero_le_one,?_⟩
    intro h _ t ht ht₁ z hz eq x
    refine ⟨lower h ht hz eq x,?_⟩
    simp_rw [← density h, ← trace h] at eq
    exact TraceOne.upper b (p h).val w ν one ht ht₁ hz eq x
  have solve := aux one
  obtain ⟨η,c,hη,hη₁,hc,bound⟩ := lowerMetric hn osc B hB
  refine ⟨η,(2 * B + Fintype.card ι * Real.exp B + 1) / c,hη,hη₁,by positivity,?_⟩
  intro h hf t ht ht₁ z hz eq x
  refine ⟨lower h ht hz eq x,?_⟩
  rw [← density h] at hf
  simp_rw [← density h, ← trace h] at eq
  obtain ⟨v, hv⟩ := solve h t ht ht₁
  exact TraceBarrier.upper (p h).val w ν ht hc
    (fun _ => Real.exp_pos _) (fun y => Real.exp_le_exp.mpr (abs_le.mp (hf y)).2)
    (b.smooth_ratio v) (hv.implicit_density ht hf) hv.implicit_laplacian
    (b.trace_mono _ _ (bound (p h) (solve h) hf t ht ht₁ v hv)) hz eq x

end PCF.LCMA
