module

public import PCF.W1pEstimate.Evolution.DensityFrame
public import PCF.W1pEstimate.Static.PressureRegular

/-! # Spatial continuity of the density evolution terms

Reuse the ordinary and mixed pressure contractions with the roles of
P and F exchanged. In the fixed charts F only needs two derivatives.
The derivative of ΔP uses the third derivatives of P in those charts.
No time continuity or curvature estimate enters this calculation.
-/

@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.Pressure.DensityFrame
open Kahler MeasureTheory Static.Pressure
open scoped ComplexConjugate Topology

variable {ι X E κ V : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MetricSpace X] [MeasurableSpace X]
  [Fintype κ] [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
  {b : DensityFrame ι X E} {a : Slice X} {δ : ℝ} {ν : Measure V}
  {q : X → E → X} {z : Atlas κ a.μ ν b.s}

/-- All ten continuity statements in Regular follow from the same
chart changes as the Green identities. -/
theorem Tests.regular (t : b.Tests δ a z) (cut : z.Cutoffs q)
    (dp : ∀ x, DifferentiableAt ℝ (b.P x) (b.s x).x)
    (rp : ∀ x, ∀ᶠ y in 𝓝 (b.s x).x, conj (b.P x y) = b.P x y)
    (hf : ∀ x, ContDiffAt ℝ 3 (b.F x) (b.s x).x) : b.Regular δ := by
  have df (x : X) := (hf x).differentiableAt (by norm_num)
  have rf (x : X) := (b.s x).real_reverseLogDensity
  have du (x : X) := (b.s x).diff_weightedNorm δ (hf x) (df x)
  have ru (x : X) := (b.s x).real_weightedNorm δ (b.F x) (rf x)
  have hp₂ (i : κ) := (t.hp i).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  have hu₁ (i : κ) := (t.hu i).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hd (i : κ) : ContDiffOn ℝ 1 (b.D ∘ (z.chart i).param) (z.chart i).U :=
    (z.chart i).smooth_normalLap (t.pu i) (t.hp i) dp rp
  have fu (i : κ) := (t.ff i).combine (t.uu i)
  have cd : Continuous b.D := cut.continuous fun i => (hd i).continuousOn
  have ch : Continuous b.H := cut.continuous fun i =>
    (z.chart i).continuousOn_mixedEnergy (t.hf i) (t.ff i) (fun x => (hf x).of_le (by norm_num))
  obtain ⟨cl, cj⟩ := cut.continuous_ordinary t.hf hu₁ fu df rf
  obtain ⟨cu, cg⟩ := cut.continuous_ordinary t.hu hu₁ t.uu du ru
  have cs : Continuous b.S := (cut.continuous_ordinary t.hf hd t.fd df rf).2.congr
    fun _ => Finset.sum_congr rfl fun _ _ => real_inner_comm _ _
  obtain ⟨cw, c₁⟩ := cut.continuous_mixed t.hf hp₂ hu₁ fu t.pu df rf dp rp
  have c₃ := cut.continuous_mixedHessian t.hf hp₂ fu t.pu df rf dp rp
  exact ⟨cd, cl, cs, ch, cg.congr (fun x => (b.s x).normalPairing_self _),
    cj, cw.neg, cu, c₁, c₃⟩

end PCF.ContinuationEstimates.Pressure.DensityFrame
