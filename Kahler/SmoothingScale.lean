module

public import Kahler.Modulus
public import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic.Linarith

/-! # One smoothing scale for a prescribed approximation tolerance

A partition on balls of radius σ gives a uniform derivative bound C.
Choose r after C. An enlarged modulus on [0, σ] allows the derivative
budgets 1/r and 1/r² at this single scale. No rate for a family of
geodesic convolutions is claimed.
-/
@[expose] public section
noncomputable section
namespace Kahler
open Set

/-- The scale is chosen before the function, but after the modulus. -/
structure SmoothingScale (w : ℝ → ℝ) (δ : ℝ) where
  W : ℝ → ℝ
  mod : Modulus W
  majorizes : ∀ t, 0 ≤ t → w t ≤ W t
  r : ℝ
  pos : 0 < r
  small : W r ≤ δ

namespace SmoothingScale
variable {X : Type*} [PseudoMetricSpace X] {w : ℝ → ℝ} {δ σ C ρ : ℝ}

theorem near (s : SmoothingScale w δ) {P : X → ℝ} (h : Near w δ P) :
    Near s.W δ P := by
  obtain ⟨v, cv, hv, e⟩ := h
  exact ⟨v, cv, fun x y => (hv x y).trans (s.majorizes _ dist_nonneg), e⟩

/-- When a quantitative mollifier is available, the original modulus suffices. -/
theorem exists_original (hw : Modulus w) (hd : 0 < δ) (hρ : 0 < ρ) :
    ∃ s : SmoothingScale w δ, s.W = w ∧ s.r < ρ := by
  obtain ⟨r, hr, h⟩ := hw.radius hd hρ
  exact ⟨⟨w, hw, fun _ _ => le_rfl, r, hr.1, h⟩, rfl, hr.2⟩

/-- The new modulus rises to δ by r and stays at most δ through σ. -/
theorem exists_after_bound (hw : Modulus w) (hd : 0 < δ) (hs : 0 < σ) (he : w σ ≤ δ)
    (hc : 0 ≤ C) (hρ : 0 < ρ) :
    ∃ s : SmoothingScale w δ, s.r < ρ ∧ s.W s.r = δ ∧
      (∀ t, s.W t ≤ max (w t) δ) ∧ C < 1/s.r ∧ C < 1/s.r^2 := by
  have h : 0 < C+1 := by linarith
  obtain ⟨r, hr, hlt⟩ := exists_between
    (lt_min (lt_min hs hρ) (lt_min zero_lt_one (one_div_pos.mpr h)))
  simp only [lt_min_iff] at hlt
  obtain ⟨⟨hsr, hrr⟩, hr₁, hrc⟩ := hlt
  let W (t : ℝ) := max (w t) (min δ (δ/r*t))
  have hm : Modulus W := by
    refine ⟨hw.at_zero.max (continuousAt_const.min
      (continuousAt_const.mul continuousAt_id)), ?_, ?_⟩
    · simp [W, hw.zero, hd.le]
    · intro x hx y hy hxy
      exact max_le_max (hw.monotone hx hy hxy)
        (min_le_min le_rfl (mul_le_mul_of_nonneg_left hxy (div_nonneg hd.le hr.le)))
  have eq : W r = δ := by
    unfold W
    rw [div_mul_cancel₀ δ hr.ne', min_self,
      max_eq_right ((hw.monotone hr.le hs.le hsr.le).trans he)]
  have h₁ : C < 1/r := by
    rw [lt_div_iff₀ hr]
    have h₂ := (lt_div_iff₀ h).mp hrc
    linarith
  refine ⟨⟨W, hm, fun _ _ => le_max_left _ _, r, hr, eq.le⟩,
    hrr, eq, fun _ => max_le_max le_rfl (min_le_left _ _), h₁, h₁.trans_le ?_⟩
  exact one_div_le_one_div_of_le (sq_pos_of_pos hr) (by
    rw [sq]
    exact mul_le_of_le_one_right hr.le hr₁.le)

variable {S : Type*} {val : S → X → ℝ} {d : S → ℝ} {s : SmoothingScale w δ}

/-- A single seminorm may dominate both derivative sizes. No time regularity
of the approximation is needed. -/
def Smooths (s : SmoothingScale w δ) (val : S → X → ℝ) (d : S → ℝ) : Prop :=
  ∀ v : X → ℝ, (∀ x y, |v x - v y| ≤ s.W (dist x y)) →
    ∃ a : S, Continuous (val a) ∧ (∀ x, |v x - val a x| ≤ s.W s.r) ∧
      d a < 1/s.r ∧ d a < 1/s.r^2

theorem Smooths.from_approximant (h : s.Smooths val d) {P v : X → ℝ} {ε : ℝ}
    (hv : ∀ x y, |v x - v y| ≤ s.W (dist x y)) (he : ∀ x, |P x - v x| < ε) :
    ∃ a : S, Continuous (val a) ∧ (∀ x, |v x - val a x| ≤ s.W s.r) ∧
      (∀ x, |P x - val a x| < ε + s.W s.r) ∧ d a < 1/s.r ∧ d a < 1/s.r^2 := by
  obtain ⟨a, ca, ha, h₁, h₂⟩ := h v hv
  exact ⟨a, ca, ha, fun x => (abs_sub_le _ (v x) _).trans_lt
    (add_lt_add_of_lt_of_le (he x) (ha x)), h₁, h₂⟩

theorem Smooths.approximate (h : s.Smooths val d) {P : X → ℝ} (hp : Near w δ P) :
    ∃ a : S, Continuous (val a) ∧ (∀ x, |P x - val a x| < δ + s.W s.r) ∧
      d a < 1/s.r ∧ d a < 1/s.r^2 := by
  obtain ⟨v, _, hv, he⟩ := s.near hp
  obtain ⟨a, ca, _, err, h₁, h₂⟩ := h.from_approximant hv he
  exact ⟨a, ca, err, h₁, h₂⟩

end SmoothingScale
end Kahler
