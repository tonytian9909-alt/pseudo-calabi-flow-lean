module

public import Kahler.LpTruncation
public import Kahler.WeightedProbability

/-! # Normalized densities associated with a nonzero Lⁿ source -/
@[expose] public section
noncomputable section
namespace Kahler
open MeasureTheory
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {n : ℕ} {r : X → ℝ}

def normalizedPower (μ : Measure X) (n : ℕ) (r : X → ℝ) (x : X) :=
  |r x| ^ n / lpNorm r n μ ^ n

theorem normalizedPower_spec (hn : 0 < n) (mem : MemLp r n μ) (pos : 0 < lpNorm r n μ) :
    let F := normalizedPower μ n r
    (∀ x, 0 ≤ F x) ∧ (∫ x, F x ∂μ) = 1 ∧ IsProbabilityMeasure (weightMeasure μ F) ∧
      weightMeasure μ (fun x => |r x|^n) = ENNReal.ofReal (lpNorm r n μ ^ n) • weightMeasure μ F := by
  intro F
  have den := pow_pos pos n
  have nn (x) : 0 ≤ F x := div_nonneg (pow_nonneg (abs_nonneg _) _) den.le
  have norm : lpNorm r n μ ^ n = ∫ x, |r x|^n ∂μ := by
    have hi := lpNorm_rpow_eq_integral_abs (Nat.cast_pos.mpr hn)
      (show MemLp r (ENNReal.ofReal (n:ℝ)) μ by simpa using mem)
    simpa only [Real.rpow_natCast,ENNReal.ofReal_natCast] using hi
  have unit : (∫ x, F x ∂μ) = 1 := by
    unfold F normalizedPower
    rw [integral_div,← norm,div_self den.ne']
  have hi := Integrable.of_integral_ne_zero (unit.trans_ne one_ne_zero)
  refine ⟨nn,unit,weightMeasure_probability nn hi unit,?_⟩
  rw [weightMeasure,weightMeasure,← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  funext x
  rw [Pi.smul_apply,smul_eq_mul,← ENNReal.ofReal_mul den.le]
  exact congrArg ENNReal.ofReal (mul_div_cancel₀ _ den.ne').symm

end Kahler
