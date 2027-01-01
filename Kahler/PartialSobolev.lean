module

public import Kahler.BasisLp
public import Kahler.DirectionalSobolev
import Mathlib.Tactic.Positivity

/-! # From partial derivatives to coordinate Sobolev bounds

The source controls each ordered partial derivative individually.
A mixed partial need not be counted twice in the input.
-/
@[expose] public section
noncomputable section
namespace Kahler
open MeasureTheory
open scoped ENNReal

variable {I E B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace E]
    {ν : Measure E} {V : Set E} {k : ℕ} {q L : ℝ} {f : E → B}

/-- A common bound on individual Lᵠ norms, including the empty list of axes. -/
def PartialBounds (ν : Measure E) (V : Set E) (b : Module.Basis I ℝ E)
    (k : ℕ) (q L : ℝ) (f : E → B) : Prop :=
  ∀ (j : ℕ), j ≤ k → ∀ w : Fin j → I,
    eLpNorm (fun y => iteratedFDeriv ℝ j f y (b ∘ w)) (.ofReal q) (ν.restrict V) ≤ .ofReal L

/-- At order j the triangle inequality uses exactly dʲ components. -/
def partialSobolevBound (d k : ℕ) (q L : ℝ) : ℝ :=
  (∑ j ∈ Finset.range (k+1), ((d : ℝ)^j * L) ^ q) ^ q⁻¹

theorem partialSobolevBound_nonneg (d k : ℕ) (q : ℝ) (hL : 0 ≤ L) :
    0 ≤ partialSobolevBound d k q L :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (by positivity) _) _

variable [Fintype I] {b : Module.Basis I ℝ E}

theorem PartialBounds.moment (h : PartialBounds ν V b k q L f)
    (coords : ∀ (x : E) (i : I), ‖b.repr x i‖ ≤ ‖x‖)
    (hq : 1 ≤ q) (hL : 0 ≤ L) {j : ℕ} (hj : j ≤ k)
    (meas : AEStronglyMeasurable (iteratedFDeriv ℝ j f) (ν.restrict V)) :
    (∫ y in V, ‖iteratedFDeriv ℝ j f y‖ ^ q ∂ν) ≤ ((Fintype.card I : ℝ)^j * L) ^ q := by
  have pos := zero_lt_one.trans_le hq
  have le := eLpNorm_le_of_basis b coords meas (ENNReal.one_le_ofReal.mpr hq) (h j hj)
  have cap := ENNReal.toReal_mono (ENNReal.mul_ne_top
    (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)) ENNReal.ofReal_ne_top) le
  rw [toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.mpr pos).ne'
    ENNReal.ofReal_ne_top meas, ENNReal.toReal_ofReal pos.le, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hL] at cap
  exact (Real.rpow_inv_le_iff_of_pos (integral_nonneg fun _ =>
    Real.rpow_nonneg (norm_nonneg _) _) (by positivity) pos).mp cap

/-- Compactness is unnecessary once the components are controlled and
the classical derivatives are measurable. -/
theorem PartialBounds.coordinateSobolev_le (h : PartialBounds ν V b k q L f)
    (coords : ∀ (x : E) (i : I), ‖b.repr x i‖ ≤ ‖x‖)
    (hq : 1 ≤ q) (hL : 0 ≤ L)
    (meas : ∀ j ≤ k, AEStronglyMeasurable (iteratedFDeriv ℝ j f) (ν.restrict V)) :
    coordinateSobolev ν V k q f ≤ partialSobolevBound (Fintype.card I) k q L := by
  refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ =>
    integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) ?_ (inv_nonneg.mpr (zero_le_one.trans hq))
  refine Finset.sum_le_sum fun j hj => ?_
  have small := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  exact h.moment coords hq hL small (meas j small)

end Kahler
