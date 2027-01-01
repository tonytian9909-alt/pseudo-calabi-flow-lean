module

public import Kahler.ComplexPowerBound
public import Kahler.ComplexPowerVariation
public import Kahler.SecondMomentVariation
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Perturbations of the unit function in a probability space

We use the expansion only along a fixed complex direction. Domination
is global in the perturbation parameter, including at zeros.
-/
@[expose] public section
namespace Kahler
open MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {b : ℝ} {v : X → ℂ}

theorem integrable_perturbation (hv : MemLp v 2 μ) (hb : 0 < b) (hi : b ≤ 1/2) (t : ℝ) :
    Integrable (fun x => ‖1 + (t : ℂ) * v x‖^b) μ := by
  have mem : MemLp (fun x => 1 + (t : ℂ) * v x) 2 μ :=
    (memLp_const 1).add (hv.const_mul (t : ℂ))
  refine integrable_norm_rpow_of_le mem.aestronglyMeasurable hb.le (by norm_num : (0:ℝ) ≤ 2)
    (by linarith) ?_
  simpa using mem.integrable_norm_rpow'

/-- Claim 3.9 in one direction. An independent test in direction iv
will identify the imaginary part of the mean. -/
theorem power_minimum (hv : MemLp v 2 μ) (hb : 0 < b) (hi : b ≤ 1/2)
    (min : ∀ t : ℝ, 1 ≤ ∫ x, ‖1 + (t : ℂ) * v x‖^b ∂μ) :
    (∫ x, (v x).re ∂μ) = 0 ∧
    (1-b) * (∫ x, (v x).re^2 ∂μ) ≤ ∫ x, (v x).im^2 ∂μ := by
  let F (t : ℝ) x := ‖1 + (t : ℂ) * v x‖^b
  let l x := b * (v x).re
  let q x := b/2 * ((v x).im^2 - (1-b) * (v x).re^2)
  have zero (x : X) : F 0 x = 1 := by simp [F]
  obtain ⟨C,_,cap⟩ := complex_power_bound hb hi
  have il : Integrable l μ := ((hv.integrable (by norm_num)).re).const_mul b
  have sq : Integrable (fun x => ‖v x‖^2) μ :=
    hv.integrable_norm_pow (p := 2) (by norm_num)
  have opt (t : ℝ) : (∫ x, F 0 x ∂μ) ≤ ∫ x, F t x ∂μ := by
    simp only [zero,integral_const,probReal_univ,one_smul]
    exact min t
  have linear (x) (t : ℝ) : t * l x = b * t * (v x).re := by unfold l; ring
  have bd (t : ℝ) (x : X) : |F t x - F 0 x - t*l x| ≤ t^2 * (C * ‖v x‖^2) := by
    rw [zero,linear]
    have a := cap ((t : ℂ) * v x)
    rw [Complex.re_ofReal_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      mul_pow,sq_abs,← mul_assoc b t] at a
    exact a.trans_eq (by ring)
  obtain ⟨h1,h2⟩ := integral_second_minimum (F := F) (q := q)
    (integrable_perturbation hv hb hi) il (sq.const_mul C) opt bd
    (fun x => by
      simp only [zero,linear]
      exact complex_power_variation b (v x))
  unfold l at h1
  rw [integral_const_mul] at h1
  have re : Integrable (fun x => (v x).re^2) μ := hv.re.integrable_sq
  have im : Integrable (fun x => (v x).im^2) μ := hv.im.integrable_sq
  unfold q at h2
  rw [integral_const_mul,integral_sub im (re.const_mul _),integral_const_mul] at h2
  exact ⟨(mul_eq_zero.mp h1).resolve_left hb.ne',
    sub_nonneg.mp (nonneg_of_mul_nonneg_right h2 (half_pos hb))⟩

end Kahler
