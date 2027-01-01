module

public import Kahler.ImplicitRicci
public import Kahler.ImplicitDensity
public import Kahler.LogMaximum
public import Kahler.CoverCurvature
import Kahler.CoverRicciShiftBounds
import Mathlib.Tactic.Linarith

/-! # The rough trace estimates of Tian–Zheng, Claim 2.3

The background curvature bound is chosen before either of the other
metrics. The old potential only needs an oscillation bound. No time
regularity of the implicit family is required.
-/
@[expose] public section
namespace PCF.LCMA
open Kahler
open scoped ComplexOrder

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X] [CompactSpace X]
  {a : ComplexCover ι κ X}

/-- The same constant bounds the scaled trace from above and its
scaled log-Laplacian from below, uniformly for all positive steps ≤ 1. -/
theorem rough (b : a.Potential) (hn : 0 < Fintype.card ι) (B A : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ u v : a.Potential, ∀ φ : X → ℝ, b.Represents u φ →
      (∀ x y, φ x - φ y ≤ A) → (∀ x, |b.ratio u x| ≤ B) →
      ∀ t : ℝ, 0 < t → t ≤ 1 → v.Represents u (fun x => -t * b.ratio v x) →
      a.Twice (fun x => Real.log (t * Wedge.trace (b.frame v x).w)) ∧
      ∀ x, t * Wedge.trace (b.frame v x).w ≤ C ∧
        -C ≤ t * v.laplacian (fun y => Real.log (t * Wedge.trace (b.frame v y).w)) x := by
  obtain ⟨R, hr, curvature⟩ := b.uniform_bisectional
  let n := (Fintype.card ι : ℝ)
  have hn' : 1 ≤ n := by unfold n; exact_mod_cast hn
  let K := (n - 1) * R
  have hk : 0 ≤ K := mul_nonneg (sub_nonneg.mpr hn') hr
  let D := (1 + (K + 1) * n) * Real.exp ((K + 1) * (A + 2 * B))
  have hd : 1 ≤ D := one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_right (mul_nonneg (by positivity) (zero_le_one.trans hn')))
    (Real.one_le_exp_iff.mpr (by positivity))
  have hkd := mul_nonneg hk (zero_le_one.trans hd)
  refine ⟨D + K * D, by linarith only [hd, hkd], ?_⟩
  intro u v φ hφ osc hf t ht ht₁ h
  have hs := b.twice_log_trace v hn ht
  refine ⟨hs, ?_⟩
  let ψ := fun y => φ y + t * b.ratio v y
  have rep : b.Represents v ψ := by
    intro i y hy
    have e := h i y hy
    unfold ψ
    linarith only [hφ i y hy, e]
  have ho : ∀ x y, ψ x - ψ y ≤ A + 2 * B := by
    have cap := h.implicit_density ht hf
    intro x y
    unfold ψ
    linarith only [osc x y, mul_le_mul_of_nonneg_left (abs_le.mp (cap x)).2 ht.le,
      mul_le_mul_of_nonneg_left (abs_le.mp (cap y)).1 ht.le,
      mul_le_mul_of_nonneg_right ht₁ hB]
  have hp : a.Twice ψ := fun i => (rep.smooth i).of_le (by norm_num)
  have low := fun x => h.implicit_log_trace hn ht hr x (curvature v x)
  intro x
  have bound : t * Wedge.trace (b.frame v x).w ≤ D := by
    refine v.bound_of_log_laplacian (n := n) ht hk
      (fun y => mul_pos ht ((b.frame v y).inverse_trace_pos hn)) hs hp ho low ?_ x
    intro y
    rw [rep.laplacian, b.frame_T_re, mul_sub]
    exact sub_le_sub (mul_le_of_le_one_left (zero_le_one.trans hn') ht₁) le_rfl
  exact ⟨by linarith only [bound, hkd],
    le_trans (by linarith only [hd, mul_le_mul_of_nonneg_left bound hk]) (low x)⟩

/-- The remaining Ricci lower bound of Claim 2.3 follows already
from the rough estimate, before improving the power of t. -/
theorem rough_ricci (b : a.Potential) (hn : 0 < Fintype.card ι) (B A : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ u v : a.Potential, ∀ φ : X → ℝ, b.Represents u φ →
      (∀ x y, φ x - φ y ≤ A) → (∀ x, |b.ratio u x| ≤ B) →
      ∀ t : ℝ, 0 < t → t ≤ 1 → v.Represents u (fun x => -t * b.ratio v x) →
      ∀ i y, y ∈ (a.e i).source →
        (v.chartRicci i y + ((C / t : ℝ) : ℂ) • v.metric i y).PosSemidef := by
  obtain ⟨R, hR, curvature⟩ := b.chartRicci_bounds b
  obtain ⟨D, hD, bound⟩ := rough b hn B A hB hA
  refine ⟨1 + R * D, by positivity, ?_⟩
  intro u v φ hφ osc hf t ht ht₁ h i y hy
  exact h.implicit_ricci_lower ht hR hD hy (curvature i y hy).1
    ((bound u v φ hφ osc hf t ht ht₁ h).2 (a.e i y)).1

end PCF.LCMA
