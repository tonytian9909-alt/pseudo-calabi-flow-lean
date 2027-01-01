module

public import LCMA.BoundedPower
public import Kahler.Pluripotential.DecreasingMeasure

/-! # The top power of a bounded relative PSH potential

Construction only uses the positive-slope equation for regularization.
The weak limit and uniqueness do not use mixed measure comparison.
-/
@[expose] public section
noncomputable section
namespace LCMA
open Kahler Kahler.ComplexCover MeasureTheory
open scoped ENNReal

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover ι κ X} {b : a.Potential} {ψ : X → ℝ} {m m' : Measure X}

theorem BoundedUnitPower.unique (h : BoundedUnitPower b ψ m)
    (k : BoundedUnitPower b ψ m') : m = m' := by
  have eq := h.raw.unique k.raw
  let c := ENNReal.ofReal b.topMass
  have nz : c ≠ 0 := (ENNReal.ofReal_pos.mpr b.topMass_pos).ne'
  have finite : c ≠ ∞ := ENNReal.ofReal_ne_top
  have res := congrArg (fun z : Measure X => c⁻¹ • z) eq
  change c⁻¹ • c • m = c⁻¹ • c • m' at res
  simpa only [smul_smul, ENNReal.inv_mul_cancel nz finite, one_smul] using res

theorem BoundedRelativePSH.exists_unique_power (h : BoundedRelativePSH b ψ)
    (solve : b.AffineMA) (hb : b.Smooth) :
    ∃! m : Measure X, IsProbabilityMeasure m ∧ BoundedUnitPower b ψ m := by
  obtain ⟨C,cap⟩ := h.bounded
  let ν : Measure (ι → ℂ) := volume
  obtain ⟨m,mass,limit⟩ := Potential.decreasing_probability (b := b) (f := ψ) ν
    ⟨-C,fun x => (abs_le.mp (cap x)).1⟩ (h.regularize solve hb)
  have p : BoundedUnitPower b ψ m := BoundedUnitPower.of_psh ν solve hb h limit
  exact ⟨m,⟨mass,p⟩,fun _ k => k.2.unique p⟩

namespace BoundedRelativePSH

/-- The background probability normalization is built in. -/
def topPower (h : BoundedRelativePSH b ψ) (solve : b.AffineMA) (hb : b.Smooth) : Measure X :=
  (h.exists_unique_power solve hb).exists.choose

theorem unitPower (h : BoundedRelativePSH b ψ) (solve : b.AffineMA) (hb : b.Smooth) :
    BoundedUnitPower b ψ (h.topPower solve hb) :=
  (h.exists_unique_power solve hb).exists.choose_spec.2

instance probability (h : BoundedRelativePSH b ψ) (solve : b.AffineMA) (hb : b.Smooth) :
    IsProbabilityMeasure (h.topPower solve hb) :=
  (h.exists_unique_power solve hb).exists.choose_spec.1

theorem topPower_eq (h : BoundedRelativePSH b ψ) (solve : b.AffineMA) (hb : b.Smooth) :
    h.topPower solve hb = m ↔ BoundedUnitPower b ψ m := by
  refine ⟨fun eq => ?_,fun p => (h.unitPower solve hb).unique p⟩
  exact eq ▸ h.unitPower solve hb

end BoundedRelativePSH
end LCMA
