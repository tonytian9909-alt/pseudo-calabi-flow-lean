module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Trim

/-! # Lᵖ estimates for representatives before and after completing a measure -/
@[expose] public section
namespace Kahler
open MeasureTheory
open scoped ENNReal

variable {X E : Type*} [m : MeasurableSpace X] (μ : Measure X)
  [NormedAddCommGroup E] {f : X → E} {p : ℝ≥0∞}

theorem trim_completion :
    μ.completion.trim (m := m) (fun _ hs => hs.nullMeasurableSet) = μ := by
  ext s hs
  exact trim_measurableSet_eq (μ := μ.completion) (m := m)
    (fun _ hr => hr.nullMeasurableSet) hs

/-- The same representative is admissible for the completed measure. -/
theorem memLp_completion (hf : MemLp f p μ) :
    MemLp (α := NullMeasurableSpace X μ) f p μ.completion := by
  apply memLp_of_memLp_trim (m := m) (fun _ hs => hs.nullMeasurableSet)
  rwa [trim_completion]

/-- For a measurable representative no choice of versions is needed. -/
theorem eLpNorm_completion (hf : StronglyMeasurable f) :
    eLpNorm (α := NullMeasurableSpace X μ) f p μ.completion = eLpNorm f p μ := by
  have eq := eLpNorm_trim (μ := μ.completion) (p := p) (m := m)
    (fun _ hs => hs.nullMeasurableSet) hf
  rw [trim_completion] at eq
  exact eq.symm

end Kahler
