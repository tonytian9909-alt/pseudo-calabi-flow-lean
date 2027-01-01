module

public import Kahler.ProbabilityFilling
public import Kahler.WeightedProbability

/-! # Domination by a probability measure with higher integrability -/
@[expose] public section
namespace Kahler
open MeasureTheory
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {n : ℕ} {q B : ℝ} {f : X → ℝ}

/-- Provide the measure inequality at the actual scale B, including
the zero-norm case. No choice of a representative of f is needed. -/
theorem dominating_density (hn : 0 < n) (hq : (n : ℝ) < q)
    (mem : MemLp f (ENNReal.ofReal q) μ) (cap : lpNorm f (ENNReal.ofReal q) μ ≤ B) :
    ∃ F : X → ℝ, (∀ x, 0 ≤ F x) ∧ (∫ x, F x ∂μ) = 1 ∧
      MemLp F (ENNReal.ofReal (q/n)) μ ∧ lpNorm F (ENNReal.ofReal (q/n)) μ ≤ 2 ∧
      weightMeasure μ (fun x => |f x|^n) ≤ ENNReal.ofReal (B^n) • weightMeasure μ F := by
  have pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hB := lpNorm_nonneg.trans cap
  rcases hB.eq_or_lt with eq|lt
  · subst B
    have zero := (lpNorm_eq_zero mem (ENNReal.ofReal_pos.mpr (pos.trans hq)).ne').mp
      (le_antisymm cap lpNorm_nonneg)
    refine ⟨fun _ => 1,fun _ => zero_le_one, by simp,memLp_const _,?_,?_⟩
    · rw [lpNorm_const (ENNReal.ofReal_pos.mpr (div_pos (pos.trans hq) pos)).ne' (NeZero.ne μ)]
      simp
    · rw [weightMeasure,weightMeasure,← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
      apply withDensity_mono
      filter_upwards [zero] with x hx
      simp [hx,zero_pow hn.ne']
  obtain ⟨low,mass,reg,bound⟩ := powerDensity_spec hn hq lt mem cap
  refine ⟨_,fun x => (div_nonneg (pow_nonneg (abs_nonneg _) _) (pow_pos lt _).le).trans
    (low x), mass,reg,bound,?_⟩
  rw [weightMeasure,weightMeasure,← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  apply withDensity_mono
  refine ae_of_all _ fun x => ?_
  rw [Pi.smul_apply,smul_eq_mul,← ENNReal.ofReal_mul (pow_pos lt _).le]
  exact ENNReal.ofReal_le_ofReal ((div_le_iff₀' (pow_pos lt _)).mp (low x))

end Kahler
