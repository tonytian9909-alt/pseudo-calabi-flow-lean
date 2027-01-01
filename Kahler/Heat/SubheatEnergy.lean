module

public import Kahler.CoverLevel

/-! # Sign of the heat energy tested by a monotone scalar contraction -/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MeasureTheory

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X] [Fintype κ]
  [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X] {a : ComplexCover ι κ X}

/-- The sign follows from the Dirichlet energy of the composite. No sign
assumption on the values of the scalar test is needed. -/
theorem subheat_energy (k : a.Potential) (w : a.Partition)
    (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure] {v : X → ℝ} (hv : a.Twice v)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hd : ∀ s, deriv f s ∈ Set.Icc (0:ℝ) 1) :
    (∫ x, f (v x) * k.laplacian v x ∂k.probability ν) ≤ 0 := by
  have estimate := (k.local_contraction w ν (z := f ∘ v) hv
    (fun x => ⟨f,hf,hd (v x),Filter.EventuallyEq.rfl⟩)).2
  exact neg_nonneg.mp ((integral_nonneg fun _ => sq_nonneg _).trans estimate)

end Kahler.ComplexCover.Potential
