module

public import Kahler.InteriorOscillation
import Mathlib.Tactic.Linarith

/-! # Local mass and logarithmic oscillation imply a pointwise lower bound

Tian–Zheng, Lemma 4.4. The estimate on each level set uses the integral
of the absolute deviation directly, so the center m in (4.24) need not
be specified as an average.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Set

variable {X : Type*} [MeasurableSpace X]

/-- A function with mean at most C on B cannot be bounded below by
more than C/b on a subset occupying a fraction b of B. -/
theorem lower_on_fraction {μ : Measure X} [IsFiniteMeasure μ] {B S : Set X}
    {f : X → ℝ} {b C d : ℝ} (hB : 0 < μ.real B) (hb : 0 < b) (hc : 0 ≤ C)
    (hi : IntegrableOn f B μ) (hn : ∀ y, 0 ≤ f y) (bound : ∫ y in B, f y ∂μ ≤ C * μ.real B)
    (hs : MeasurableSet S) (sub : S ⊆ B) (mass : b * μ.real B ≤ μ.real S)
    (low : ∀ y ∈ S, d ≤ f y) : d ≤ C / b := by
  have le := setIntegral_mono_on (integrable_const (μ := μ) d).integrableOn
    (hi.mono_set sub) hs low
  rw [setIntegral_const, smul_eq_mul] at le
  apply le_of_mul_le_mul_left _ ((mul_pos hb hB).trans_le mass)
  calc
    μ.real S * d ≤ ∫ y in S, f y ∂μ := le
    _ ≤ ∫ y in B, f y ∂μ := setIntegral_mono_set hi (ae_of_all _ hn) (ae_of_all _ sub)
    _ ≤ C * μ.real B := bound
    _ = b * μ.real B * (C / b) := by rw [mul_right_comm, mul_div_cancel₀ _ hb.ne']
    _ ≤ μ.real S * (C / b) := mul_le_mul_of_nonneg_right mass (div_nonneg hc hb.le)

namespace ComplexCover.Potential

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X]
  {a : ComplexCover ι κ X}

/-- The sublevel mass (4.12) and the logarithmic estimate (4.24) for
every positive classical supersolution, before imposing (4.10c). -/
def LogTests (g : a.Potential) (μ : Measure X) (ρ : X → ℝ)
    (D B I : Set X) (r b C : ℝ) : Prop :=
  0 < μ.real B ∧ MeasurableSet B ∧
    ∀ w, a.Twice w → (∀ x ∈ D, 0 < w x) →
      (∀ x ∈ D, r * (ρ x * g.laplacian w x) ≤ w x) →
      (∀ x ∈ I, b * μ.real B ≤ μ.real (B ∩ {y | w y ≤ 4 * w x})) ∧
      ∃ m : ℝ, IntegrableOn (fun y => |Real.log (w y) - m|) B μ ∧
        ∫ y in B, |Real.log (w y) - m| ∂μ ≤ C * μ.real B

variable {g : a.Potential} {μ : Measure X} [IsFiniteMeasure μ] [BorelSpace X]
  {ρ : X → ℝ} {D B I : Set X} {r b C : ℝ}

/-- The upper level set costs 2C and the lower level set costs C/b.
The remaining factor 1/8 is the ratio of the two level thresholds. -/
theorem LogTests.density (test : g.LogTests μ ρ D B I r b C) (hb : 0 < b)
    (hc : 0 ≤ C) (subB : B ⊆ D) (subI : I ⊆ D) :
    g.DensityToPoint μ ρ D B I r (Real.exp (-(2 * C + C / b)) / 8) := by
  intro w hw pos op half x hx
  obtain ⟨hB,meas,tests⟩ := test
  obtain ⟨low,m,hi,bound⟩ := tests w hw pos op
  have mw := (a.continuous_test hw).measurable
  have first : Real.log (1/2) - m ≤ C / (1/2) := by
    refine lower_on_fraction hB (by norm_num) hc hi (fun _ => abs_nonneg _) bound
      (meas.inter (measurableSet_le (measurable_const (a := (1:ℝ)/2)) mw))
      inter_subset_left (by linarith only [half]) ?_
    intro y hy
    exact (sub_le_sub_right (Real.log_le_log (by norm_num : (0 : ℝ) < 1/2) hy.2) m).trans
      (le_abs_self _)
  have second : m - Real.log (4 * w x) ≤ C / b := by
    refine lower_on_fraction hB hb hc hi (fun _ => abs_nonneg _) bound
      (meas.inter (measurableSet_le mw measurable_const)) inter_subset_left (low x hx) ?_
    intro y hy
    rw [abs_sub_comm]
    exact (sub_le_sub_left (Real.log_le_log (pos y (subB hy.1)) hy.2) m).trans (le_abs_self _)
  have comp : Real.log (1/2) + -(2 * C + C / b) ≤ Real.log (4 * w x) := by
    linarith only [first, second]
  have exp := Real.exp_le_exp.mpr comp
  rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 1/2),
    Real.exp_log (mul_pos (by norm_num) (pos x (subI hx)))] at exp
  linarith only [exp]

end ComplexCover.Potential
end Kahler
