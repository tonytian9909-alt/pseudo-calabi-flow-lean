module

public import PCF.W1pEstimate.Static.CoverMetric
import Mathlib.Tactic.Linarith

/-! # Transferring a gradient moment between two Kähler metrics

A bound at order 2p for the moving gradient length can be used at
order p − 1 in the static trace estimate. Both gradient lengths come
from the same log-density ratio on a single slice.
-/
@[expose] public section
namespace PCF.ContinuationEstimates.Static
open Kahler MeasureTheory Set

variable {n : ℕ} {p q : ℝ}

/-- The same order suffices for the lower moment in the moving metric. -/
theorem traceOrder_moment (order : traceOrder n q + 1 ≤ p) : q ≤ 2*p := by
  obtain ⟨hp, hq, _⟩ := traceOrder_bounds n q
  linarith only [order, hp, hq]

variable {κ M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  [Fintype κ] {a : ComplexCover (Fin n) κ M} {b u : a.Potential} {φ : M → ℝ}
  {A B K V Z : ℝ}

/-- The moment and its moving volume are the only integral bounds
required. The comparison retains the actual background volume. -/
theorem MetricSlice.compare_cover (h : b.Represents u φ) (w : a.Partition)
    (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]
    (hq : 0 < q) (order : traceOrder n q + 1 ≤ p)
    (hk : 0 ≤ K) (hn : 0 < n) (hv : 0 < V) (hB : 0 ≤ B)
    (ha : ∀ x, |φ x| ≤ A) (hr : ∀ x i j, -K ≤ (b.frame u x).R i j)
    (hf : ∀ x, |b.ratio u x| ≤ B) (vol : (u.volume ν).real univ ≤ V)
    (hz : moment (u.volume ν) (2*p) (fun x => Trace.gradientAt (b.frame u x)) ≤ Z) :
    let hp := lt_of_lt_of_le (traceOrder_bounds n q).1 (le_sub_iff_add_le.mpr order)
    let k := Trace.parameters hp hk hn hv A B
    sobolev (b.volume ν) q (b.ratio u) (fun x => fixedGradientAt (b.frame u x)) ≤
      k.sobolevCost ((b.volume ν).real univ) B q Z := by
  intro hp k
  let := b.volume_finite ν
  obtain ⟨_, h₁, h₂⟩ := traceOrder_bounds n q
  have bound : ∀ x, |densityAt (b.frame u x)| ≤ B := by
    simp_rw [densityAt_frame]
    exact hf
  have cmp := MetricSlice.compare (Z := Z) (b.frame u) hp hk hn hv hq
    (by rw [sub_add_cancel]; exact h₁.trans order)
    (by rw [sub_add_cancel]; exact h₂.trans order) hB bound
    (MetricSlice.of_cover h w ν _ ha hr) vol (by rwa [sub_add_cancel])
  simp_rw [densityAt_frame] at cmp
  exact cmp

end PCF.ContinuationEstimates.Static
