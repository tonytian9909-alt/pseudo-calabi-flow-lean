module

public import Kahler.Pluripotential.CapacityPSH
public import Kahler.SubmeanRegularization
import Kahler.Pluripotential.DecreasingApprox

/-! # Smooth local approximation of bounded plurisubharmonic tests

The range [0,1] is available before the shift and strict monotonicity
after the shift. No continuity or uniform convergence of the original
test is needed.
-/
@[expose] public section
namespace Kahler.InverseCapacity
open Set MeasureTheory Filter
open scoped ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {Ω K : Set E} {v : Ω → ℝ}

theorem CapacityTest.decreasing (hv : CapacityTest (psh Ω) v) (ν : Measure E)
    [ν.IsAddHaarMeasure] (op : IsOpen Ω) (ck : IsCompact K) (sub : K ⊆ Ω) :
    ∃ (g : ℕ → E → ℝ) (d : ℕ → ℝ),
      (∀ j, ContDiff ℝ ∞ (g j) ∧ ContinuousPSHOn (interior K) (g j) ∧
        ∀ x ∈ K, g j x ∈ Icc (0:ℝ) 1) ∧
      ∀ x ∈ K, StrictAnti (fun j => g j x + d j) ∧
        Tendsto (fun j => g j x + d j) atTop (𝓝 (extension Ω v x)) := by
  obtain ⟨usc,bd,p⟩ := hv.extension_properties op
  exact decreasing_approximation
    (A := fun f => ContDiff ℝ ∞ f ∧ ContinuousPSHOn (interior K) f ∧
      ∀ x ∈ K, f x ∈ Icc (0:ℝ) 1) usc (fun x => (bd x).2) (fun _ h => h.1.continuous)
    (fun _ ch gap _ he => p.smooth_between ν op ck sub usc bd ch gap he)

end Kahler.InverseCapacity
