module

public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! # Filling the mass of a nonnegative function on a probability space

Adding the missing mass as a constant preserves pointwise domination.
For the normalized n-th power of an L^q function this gives a probability
density bounded in L^(q/n) by two, independently of the initial bound.
-/
@[expose] public section
noncomputable section
namespace Kahler
open MeasureTheory
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Add the constant needed to obtain unit integral on a probability space. -/
def fillProbability (μ : Measure X) (f : X → ℝ) (x : X) : ℝ :=
  f x + (1 - ∫ y, f y ∂μ)

/-- The norm cost of filling is at most one, including when p = ∞. -/
theorem fillProbability_spec [IsProbabilityMeasure μ] {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) (mem : MemLp f p μ) (cap : lpNorm f p μ ≤ 1) :
    (∀ x, f x ≤ fillProbability μ f x) ∧ (∫ x, fillProbability μ f x ∂μ) = 1 ∧
      MemLp (fillProbability μ f) p μ ∧ lpNorm (fillProbability μ f) p μ ≤ 2 := by
  let m := ∫ x, f x ∂μ
  have hm : 0 ≤ m := integral_nonneg hf
  have le : m ≤ 1 := by
    calc
      m ≤ lpNorm f 1 μ := by
        rw [lpNorm_one_eq_integral_norm mem.aestronglyMeasurable]
        exact (Real.le_norm_self _).trans (norm_integral_le_integral_norm _)
      _ ≤ lpNorm f p μ :=
        ENNReal.toReal_mono mem.eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le hp)
      _ ≤ 1 := cap
  refine ⟨fun _ => le_add_of_nonneg_right (sub_nonneg.mpr le), ?_,
    mem.add (memLp_const (1 - m)), ?_⟩
  · unfold fillProbability
    rw [integral_add (mem.integrable hp) (integrable_const _), integral_const, probReal_univ,
      one_smul, add_sub_cancel]
  · refine (lpNorm_add_le (g := fun _ => 1 - m) mem hp).trans ?_
    rw [lpNorm_const (zero_lt_one.trans_le hp).ne' (NeZero.ne μ), probReal_univ,
      Real.one_rpow, mul_one, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr le)]
    exact (add_le_add cap (sub_le_self _ hm)).trans_eq one_add_one_eq_two

variable {n : ℕ} {q B : ℝ} {h : X → ℝ}

/-- Taking a power changes the exponent before any probability normalization. -/
theorem memLp_abs_pow_div (hn : 0 < n) (hq : 0 < q) (hB : 0 < B)
    (mem : MemLp h (ENNReal.ofReal q) μ) :
    MemLp (fun x => |h x| ^ n / B ^ n) (ENNReal.ofReal (q / n)) μ ∧
    lpNorm (fun x => |h x| ^ n / B ^ n) (ENNReal.ofReal (q / n)) μ =
      (lpNorm h (ENNReal.ofReal q) μ / B) ^ n := by
  have pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  let f := fun x => |h x| ^ n
  have norm : eLpNorm f (ENNReal.ofReal (q / n)) μ = eLpNorm h (ENNReal.ofReal q) μ ^ n := by
    have eq := eLpNorm_norm_rpow (p := ENNReal.ofReal (q / n)) h mem.aestronglyMeasurable pos
    rw [← ENNReal.ofReal_mul' pos.le, div_mul_cancel₀ _ pos.ne'] at eq
    simpa only [Real.norm_eq_abs, Real.rpow_natCast, ENNReal.rpow_natCast] using eq
  have fm : MemLp f (ENNReal.ofReal (q / n)) μ := by
    rw [memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.mpr (div_pos hq pos)), norm]
    exact ENNReal.pow_lt_top mem.eLpNorm_lt_top
  have point : (fun x => |h x| ^ n / B ^ n) = (B ^ n)⁻¹ • f := by
    funext x
    rw [Pi.smul_apply, smul_eq_mul, mul_comm, div_eq_mul_inv]
  rw [point, lpNorm_const_smul]
  refine ⟨fm.const_smul _, ?_⟩
  rw [coe_nnNorm, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (pow_pos hB _)),
    ← toReal_eLpNorm, norm, ENNReal.toReal_pow, toReal_eLpNorm, div_pow, div_eq_mul_inv, mul_comm]

/-- Tian–Zheng §5.3.7, Step 2. The integral and norm use the same
probability measure. The construction does not divide by the actual
norm of h, which may vanish. -/
def powerDensity (μ : Measure X) (n : ℕ) (B : ℝ) (h : X → ℝ) : X → ℝ :=
  fillProbability μ (fun x => |h x| ^ n / B ^ n)

theorem powerDensity_spec [IsProbabilityMeasure μ] (hn : 0 < n) (hq : (n : ℝ) < q)
    (hB : 0 < B) (mem : MemLp h (ENNReal.ofReal q) μ)
    (cap : lpNorm h (ENNReal.ofReal q) μ ≤ B) :
    let F := powerDensity μ n B h
    (∀ x, |h x| ^ n / B ^ n ≤ F x) ∧ (∫ x, F x ∂μ) = 1 ∧
      MemLp F (ENNReal.ofReal (q / n)) μ ∧ lpNorm F (ENNReal.ofReal (q / n)) μ ≤ 2 := by
  have pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  obtain ⟨fm,eq⟩ := memLp_abs_pow_div hn (pos.trans hq) hB mem
  refine fillProbability_spec (ENNReal.one_le_ofReal.mpr ((one_lt_div pos).mpr hq).le)
    (fun _ => div_nonneg (pow_nonneg (abs_nonneg _) _) (pow_pos hB _).le) fm ?_
  rw [eq]
  exact pow_le_one₀ (div_nonneg lpNorm_nonneg hB.le) ((div_le_one hB).mpr cap)

end Kahler
