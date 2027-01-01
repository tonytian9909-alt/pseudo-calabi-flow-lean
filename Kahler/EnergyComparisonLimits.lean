module

public import Kahler.ExtremalEnergy
public import Kahler.EnergySegmentBound

/-! # Energy comparison on an ordered segment

The localized truncation and the regularization in Claim 5.17 may use
different parameters. The same limit lemma applies at either step.
The variation hypotheses refer to the actual energy along the affine
segment, including its right derivative at the lower endpoint.
-/
@[expose] public section
noncomputable section
namespace Kahler.InverseCapacity
open MeasureTheory Set Filter
open scoped Topology

variable {X : Type*} [MeasurableSpace X] {MA : (X → ℝ) → Measure X}
  {u v : X → ℝ} {N : ℕ}

/-- Three pairings, including the mixed one against the lower obstacle. -/
structure Comparison (MA : (X → ℝ) → Measure X) (N : ℕ) (u v : X → ℝ) : Prop where
  left : Integrable u (MA u)
  right : Integrable v (MA v)
  mixed : Integrable v (MA u)
  lower : energy MA v ≤ energy MA u
  upper : energy MA u - energy MA v ≤ ((N:ℝ)+1) * ∫ x, v x - u x ∂MA u

/-- The geometric steps are the two variations and their signs. -/
def segmentEnergy (MA : (X → ℝ) → Measure X) (u v : X → ℝ) (s : ℝ) : ℝ :=
  energy MA ((1-s) • u + s • v)

theorem Comparison.of_variations {d dd : ℝ → ℝ}
    (iu : Integrable u (MA u)) (iv : Integrable v (MA v)) (im : Integrable v (MA u))
    (cont : ContinuousOn (segmentEnergy MA u v) (Icc 0 1))
    (initial : HasDerivWithinAt (segmentEnergy MA u v)
      (-(((N:ℝ)+1) * ∫ x, v x - u x ∂MA u)) (Icc 0 1) 0)
    (first : ∀ s ∈ Ioo 0 1, HasDerivAt (segmentEnergy MA u v) (d s) s)
    (second : ∀ s ∈ Ioo 0 1, HasDerivAt d (dd s) s)
    (dec : ∀ s ∈ Ioo 0 1, d s ≤ 0)
    (curv : ∀ s ∈ Ioo 0 1, 0 ≤ dd s) :
    Comparison MA N u v := by
  have b := EnergySegment.bounds cont initial first second dec curv
  simp only [segmentEnergy, sub_zero, sub_self, one_smul, zero_smul, zero_add, add_zero] at b
  exact ⟨iu, iv, im, sub_nonneg.mp b.1, b.2⟩

private theorem drop_eq (MA : (X → ℝ) → Measure X) (u v : X → ℝ) :
    energy MA u - energy MA v = (∫ x, v x ∂MA v) - ∫ x, u x ∂MA u := by
  rw [energy, energy, integral_neg, integral_neg, neg_sub_neg]

/-- No weak convergence assumption on measures alone can replace the
mixed pairing when both the measure and its test function vary. -/
theorem Comparison.of_limits {ι : Type*} {l : Filter ι} [l.NeBot]
    {U V : ι → X → ℝ}
    (iu : Integrable u (MA u)) (iv : Integrable v (MA v)) (im : Integrable v (MA u))
    (a : Tendsto (fun i => ∫ x, U i x ∂MA (U i)) l (𝓝 (∫ x, u x ∂MA u)))
    (b : Tendsto (fun i => ∫ x, V i x ∂MA (V i)) l (𝓝 (∫ x, v x ∂MA v)))
    (c : Tendsto (fun i => ∫ x, V i x ∂MA (U i)) l (𝓝 (∫ x, v x ∂MA u)))
    (ev : ∀ᶠ i in l, Comparison MA N (U i) (V i)) :
    Comparison MA N u v := by
  have bounds := EnergySegment.of_pairing_limits (K := (N:ℝ)+1) a b c <|
    ev.mono fun i h => by
      rw [← drop_eq, ← integral_sub h.mixed h.left]
      exact ⟨sub_nonneg.mpr h.lower, h.upper⟩
  rw [← drop_eq, ← integral_sub im iu] at bounds
  exact ⟨iu, iv, im, sub_nonneg.mp bounds.1, bounds.2⟩

end Kahler.InverseCapacity
