module

public import Kahler.PartitionIntegral
public import Mathlib.MeasureTheory.Function.L2Space

/-! # Passing test bounds through a fixed finite partition -/

@[expose] public section
namespace Kahler.ComplexCover.Partition
open MeasureTheory

variable {ι κ M : Type*} [Fintype ι] [Fintype κ] [MetricSpace M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] {a : ComplexCover ι κ M}

/-- The norm on the test side may be either the energy norm or the
value norm. Only the fixed multiplier needs global L² integrability. -/
theorem pairing_bound (w : a.Partition) {μ : Measure M} [IsFiniteMeasure μ]
    {f : M → ℝ} (mem : MemLp f 2 μ) {Z : Type*} (F : Z → M → ℝ) (N : Z → ℝ)
    (cont : ∀ z, Continuous (F z))
    (h : ∀ i, ∃ C : ℝ, 0 ≤ C ∧ ∀ z, |∫ x, f x * w.w i x * F z x ∂μ| ≤ C * N z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, |∫ x, f x * F z x ∂μ| ≤ C * N z := by
  choose C hC cap using h
  refine ⟨∑ i, C i, Finset.sum_nonneg fun i _ => hC i,fun z => ?_⟩
  have int (i : κ) : Integrable (fun x => f x * w.w i x * F z x) μ := by
    have m : MemLp (fun x => w.w i x * F z x) 2 μ :=
      ((w.continuous i).mul (cont z)).memLp_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    simp only [mul_assoc]
    exact mem.integrable_mul m
  have eq (x) : f x * F z x =
      ∑ i, f x * w.w i x * F z x := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, w.one, mul_one]
  simp_rw [eq]
  rw [integral_finsetSum _ (fun i _ => int i), Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => cap i z)

end Kahler.ComplexCover.Partition
