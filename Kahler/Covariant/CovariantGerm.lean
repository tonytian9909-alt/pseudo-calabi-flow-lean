module

public import Kahler.Covariant.CovariantNorm

/-! # Locality of covariant derivatives and norms on a cover -/
@[expose] public section
open Set

namespace Kahler.Covariant

/-- Covariant derivatives only use the germ of a tensor on an open chart. -/
theorem iterated_eqOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {T S : E → Tensor E m} {s : Set E} (op : IsOpen s) (eq : EqOn T S s)
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (k : ℕ) : EqOn (iterated Γ T k) (iterated Γ S k) s := by
  induction k with
  | zero => exact eq
  | succ k ih =>
    intro x hx
    have germ := ih.eventuallyEq_of_mem (op.mem_nhds hx)
    rw [iterated_succ, iterated_succ, derivative, derivative, germ.fderiv_eq, ih hx]

end Kahler.Covariant

namespace Kahler.ComplexCover.Potential
open Kahler.Covariant

/-- Extensions of the coefficients outside the chart domains do not
affect the background norm, in any order. -/
theorem covariantNorm_congr {ι κ X : Type*} [Fintype ι] [DecidableEq ι]
    [TopologicalSpace X] {a : ComplexCover ι κ X} (b : a.Potential)
    {m : ℕ} {T S : κ → (ι → ℂ) → Tensor (ι → ℂ) m}
    (eq : ∀ i, EqOn (T i) (S i) (a.e i).source) (k : ℕ) :
    b.covariantNorm T k = b.covariantNorm S k := by
  suffices h : b.covariantValues T k = b.covariantValues S k from congrArg sSup h
  unfold covariantValues
  congr 1
  ext z
  apply exists_congr
  intro i
  apply exists_congr
  intro y
  refine and_congr_right fun hy => ?_
  have same (j : ℕ) := iterated_eqOn (a.e i).open_source (eq i)
    (christoffel (b.realChart i)) j hy
  simp only [normInFrame, same]

end Kahler.ComplexCover.Potential
