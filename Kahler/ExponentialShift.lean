module

public import Kahler.ChartConvergence
public import Kahler.CoverShift
import Mathlib.Tactic.Abel

/-! # Exponential estimates after a spatially constant change of potential

Changing the representative contributes only to the zeroth scalar
error. Every derivative of positive order and every metric error is
unchanged, even if the constants vary with time.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open Set
open scoped Matrix.Norms.Operator

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X]
  {a : ComplexCover ι κ X} {b : a.Potential} {U V : ℝ → X → ℝ}
  {ψ χ : X → ℝ} {δ γ s k B : ℝ} {A : ℝ → ℝ}

theorem ExponentialFrom.weaken (h : b.ExponentialFrom U ψ δ s)
    (hs : 0 ≤ s) (le : γ ≤ δ) : b.ExponentialFrom U ψ γ s := by
  have cmp {C t : ℝ} (hc : 0 ≤ C) (ht : s ≤ t) :
      C * Real.exp (-δ*t) ≤ C * Real.exp (-γ*t) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg le) (hs.trans ht))) hc
  obtain ⟨⟨D,hD,cap⟩,jets⟩ := h
  refine ⟨⟨D,hD,fun t ht x => (cap t ht x).trans (cmp hD ht)⟩,fun m i K hk sub => ?_⟩
  obtain ⟨C,hC,bound⟩ := jets m i K hk sub
  exact ⟨C,hC,fun t ht {_ _} p q j hj l hl y hy =>
    (bound t ht p q j hj l hl y hy).trans (cmp hC ht)⟩

theorem ExponentialFrom.add_constant (h : b.ExponentialFrom U ψ δ s)
    (shift : ∀ t ≥ s, ∀ x, V t x = U t x + A t) (limit : ∀ x, χ x = ψ x + k)
    (nn : 0 ≤ B) (err : ∀ t ≥ s, |A t - k| ≤ B * Real.exp (-δ*t)) :
    b.ExponentialFrom V χ δ s := by
  have eq (t) (ht : s ≤ t) (x) : V t x - χ x = (U t x - ψ x) + (A t - k) := by
    rw [shift t ht,limit]
    abel
  obtain ⟨⟨D,hD,cap⟩,jets⟩ := h
  refine ⟨⟨D+B,add_nonneg hD nn,fun t ht x => ?_⟩,fun m i K hk sub => ?_⟩
  · rw [eq t ht,add_mul]
    exact (abs_add_le _ _).trans (add_le_add (cap t ht x) (err t ht))
  obtain ⟨C,hC,bound⟩ := jets m i K hk sub
  refine ⟨C+B,add_nonneg hC nn,fun t ht {u v} p q j hj l hl y hy => ?_⟩
  have p' : b.Represents (u.shift (A t)) (U t) := by
    simpa only [shift t ht,add_sub_cancel_right] using p.shift (A t)
  have q' : b.Represents (v.shift k) ψ := by
    simpa only [limit,add_sub_cancel_right] using q.shift k
  have orig := bound t ht p' q' j hj l hl y hy
  rw [shift_metric,shift_metric] at orig
  have diff : (V t - χ) ∘ a.e i =
      fun z => ((U t - ψ) ∘ a.e i) z + (A t - k) := funext fun _ => eq t ht _
  rw [diff,add_mul]
  cases j with
  | zero =>
    rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at orig
    rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs]
    exact (add_le_add_left (abs_add_le _ _) _).trans
      ((add_right_comm _ _ _).trans_le (add_le_add orig (err t ht)))
  | succ j =>
    rw [iteratedFDeriv_add_const (Nat.succ_pos j)]
    exact orig.trans (le_add_of_nonneg_right (mul_nonneg nn (Real.exp_pos _).le))

theorem ExponentialTo.add_constant (h : b.ExponentialTo U ψ)
    (shift : ∀ t ≥ 0, ∀ x, V t x = U t x + A t) (limit : ∀ x, χ x = ψ x + k)
    (hg : 0 < γ) (nn : 0 ≤ B) (err : ∀ t ≥ 0, |A t - k| ≤ B * Real.exp (-γ*t)) :
    b.ExponentialTo V χ := by
  obtain ⟨δ,hd,rate⟩ := h
  refine ⟨min δ γ,lt_min hd hg,fun s hs =>
    ((rate s hs).weaken hs.le (min_le_left _ _)).add_constant
      (fun t ht => shift t (hs.le.trans ht)) limit nn ?_⟩
  intro t ht
  have pos := hs.le.trans ht
  exact (err t pos).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) pos)) nn)

end Kahler.ComplexCover.Potential
