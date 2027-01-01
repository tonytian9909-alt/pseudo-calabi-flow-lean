module

public import Kahler.Parabolic.ParabolicExtrema
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-! # A logarithmic test at a spatial extremum

The difference between the coefficient of the potential and the loss
in the logarithmic inequality is chosen to be one. Only the oscillation
of the potential enters the resulting bound.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open Set

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M] [CompactSpace M]
  {a : ComplexCover ι κ M} (v : a.Potential)

/-- A positive quantity with a linear loss in its log-Laplacian is
bounded if a bounded-oscillation potential absorbs that loss. -/
theorem bound_of_log_laplacian {T ψ : M → ℝ} {t K n D : ℝ}
    (ht : 0 < t) (hK : 0 ≤ K) (hp : ∀ x, 0 < T x)
    (hf : a.Twice (fun x => Real.log (T x))) (hd : a.Twice ψ)
    (osc : ∀ x y, ψ x - ψ y ≤ D)
    (low : ∀ x, -1 - K * T x ≤ t * v.laplacian (fun y => Real.log (T y)) x)
    (high : ∀ x, t * v.laplacian ψ x ≤ n - T x) (x : M) :
    T x ≤ (1 + (K + 1) * n) * Real.exp ((K + 1) * D) := by
  have hw := hd.linear hf (K + 1) (-1)
  obtain ⟨y, _, hm⟩ := isCompact_univ.exists_isMinOn ⟨x, mem_univ _⟩
    (a.continuous_test hw).continuousOn
  have lap := v.laplacian_nonneg_of_isLocalMin hw (hm.isLocalMin (by simp))
  rw [v.laplacian_linear hd hf] at lap
  have h : 0 ≤ K + 1 := by positivity
  have bound : T y ≤ 1 + (K + 1) * n := by
    linarith only [mul_nonneg ht.le lap, low y, mul_le_mul_of_nonneg_left (high y) h]
  have diff : Real.log (T x) ≤ Real.log (T y) + (K + 1) * D := by
    have cmp : (K + 1) * ψ y + -1 * Real.log (T y) ≤
        (K + 1) * ψ x + -1 * Real.log (T x) := hm (mem_univ x)
    linarith only [cmp, mul_le_mul_of_nonneg_left (osc x y) h]
  have e := Real.exp_le_exp.mpr diff
  rw [Real.exp_add, Real.exp_log (hp x), Real.exp_log (hp y)] at e
  exact e.trans (mul_le_mul_of_nonneg_right bound (Real.exp_pos _).le)

end Kahler.ComplexCover.Potential
