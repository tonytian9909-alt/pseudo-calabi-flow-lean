module

public import Kahler.Moment

/-! # Scalar W¹ᵠ estimates with a prescribed gradient length

For 0 < q < ∞ we use the sum of the two unnormalized Lᵠ quantities. This
is a norm convention for q ≥ 1. For q < 1 we only use the formula. The
geometric application must identify g with the nonnegative length of the
gradient of F in the chosen metric, and establish integrability. The
formula by itself makes no assertion about existence of weak derivatives.
-/

@[expose] public section
noncomputable section
namespace Kahler
open MeasureTheory Set

variable {X : Type*} [MeasurableSpace X]

/-- The argument g is the gradient length, not its square. -/
def sobolev (μ : Measure X) (q : ℝ) (F g : X → ℝ) : ℝ :=
  moment μ q (fun x => |F x|) ^ q⁻¹ + moment μ q g ^ q⁻¹

variable [TopologicalSpace X] [CompactSpace X] [BorelSpace X]
variable {μ : Measure X} [IsFiniteMeasure μ] {q B V D : ℝ} {F g : X → ℝ}

/-- Control the zeroth order term without assuming volume one. -/
theorem abs_moment_le (hq : 0 < q) (hB : 0 ≤ B) (hc : Continuous F)
    (hf : ∀ x, |F x| ≤ B) (hv : μ.real univ ≤ V) :
    moment μ q (fun x => |F x|) ≤ V * B ^ q := by
  have h := moment_mono (μ := μ) hq.le hc.abs (continuous_const (y := B))
    (fun _ => abs_nonneg _) hf
  unfold moment at h
  rw [integral_const, smul_eq_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right hv (Real.rpow_nonneg hB q))

theorem sobolev_le (hq : 0 < q) (hB : 0 ≤ B) (hc : Continuous F)
    (hf : ∀ x, |F x| ≤ B) (hv : μ.real univ ≤ V) (hd : moment μ q g ^ q⁻¹ ≤ D) :
    sobolev μ q F g ≤ (V * B ^ q) ^ q⁻¹ + D :=
  add_le_add (Real.rpow_le_rpow (moment_nonneg μ q (fun x => abs_nonneg (F x)))
    (abs_moment_le hq hB hc hf hv) (inv_nonneg.mpr hq.le)) hd

end Kahler
