module

public import PCF.LCMA.ShiftedCover
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Kahler.CurveDensity
import Kahler.HeatLinearity
import Mathlib.Tactic.NormNum

/-! # The trace resolvent in complex dimension one

The volume ratio cancels the sole inverse eigenvalue. Thus the source
is identically one and the shifted equation has a constant solution.
Neither comparison of the metrics nor bounds on the log density enter.
-/
@[expose] public section
namespace PCF.LCMA.TraceOne
open Kahler MeasureTheory

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X]
  {a : ComplexCover ι κ X} (b u : a.Potential)

theorem source_eq_one (one : Fintype.card ι = 1) (x : X) :
    Real.exp (b.ratio u x) * Wedge.trace (b.frame u x).w = 1 := by
  rw [u.curve_trace b one, b.ratio_swap u, ← Real.exp_add, add_neg_cancel, Real.exp_zero]

variable [Fintype κ] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure] {t : ℝ} {z : X → ℝ}
include w ν

theorem solution_eq_const (one : Fintype.card ι = 1) (ht : 0 < t) (hz : a.Twice z)
    (eq : ∀ x, t⁻¹ * z x - Real.exp (b.ratio u x) * u.laplacian z x =
      Real.exp (b.ratio u x) * Wedge.trace (b.frame u x).w) : z = fun _ => t := by
  refine Shifted.unique (g := u) (ρ := fun x => Real.exp (b.ratio u x)) w ν
    (inv_pos.mpr ht) (fun _ => Real.exp_pos _) hz (fun _ => contDiffOn_const) ?_
  intro x
  rw [eq, source_eq_one b u one, u.laplacian_const, mul_zero, sub_zero, inv_mul_cancel₀ ht.ne']

theorem upper (one : Fintype.card ι = 1) (ht : 0 < t) (ht₁ : t ≤ 1) (hz : a.Twice z)
    (eq : ∀ x, t⁻¹ * z x - Real.exp (b.ratio u x) * u.laplacian z x =
      Real.exp (b.ratio u x) * Wedge.trace (b.frame u x).w) :
    ∀ x, z x ≤ 1 * t ^ (1 / 2 : ℝ) := by
  rw [solution_eq_const b u w ν one ht hz eq, one_mul]
  exact fun _ => Real.self_le_rpow_of_le_one ht.le ht₁ (by norm_num)

end PCF.LCMA.TraceOne
