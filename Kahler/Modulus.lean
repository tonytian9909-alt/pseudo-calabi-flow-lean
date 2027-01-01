module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Common moduli and approximation at a prescribed tolerance
A single allowed tolerance is weaker than having the same modulus
for arbitrarily small tolerances. No evolution equation is used here.
-/

@[expose] public section
namespace Kahler

variable {H X : Type*} [PseudoMetricSpace X]

structure Modulus (w : ℝ → ℝ) : Prop where
  at_zero : ContinuousAt w 0
  zero : w 0 = 0
  monotone : MonotoneOn w (Set.Ici 0)

theorem Modulus.nonneg {w : ℝ → ℝ} (hw : Modulus w) (r : ℝ) (hr : 0 ≤ r) : 0 ≤ w r :=
  hw.zero.symm.le.trans (hw.monotone le_rfl hr hr)

/-- A common scale for any positive tolerance, independent of the family. -/
theorem Modulus.radius {w : ℝ → ℝ} (hw : Modulus w) {δ ρ : ℝ} (hd : 0 < δ)
    (hρ : 0 < ρ) : ∃ r ∈ Set.Ioo 0 ρ, w r ≤ δ := by
  obtain ⟨d, h, hu⟩ := Metric.continuousAt_iff.mp hw.at_zero _ hd
  obtain ⟨r, hr, hh⟩ := exists_between (lt_min h hρ)
  obtain ⟨hd', hρ'⟩ := lt_min_iff.mp hh
  have he := hu (x := r) (by simpa [Real.dist_eq, abs_of_pos hr] using hd')
  rw [Real.dist_eq, hw.zero, sub_zero] at he
  exact ⟨r, ⟨hr, hρ'⟩, (le_abs_self _).trans he.le⟩

/-- One slice and one prescribed tolerance. -/
def Near (w : ℝ → ℝ) (δ : ℝ) (u : X → ℝ) : Prop :=
  ∃ v : X → ℝ, Continuous v ∧
    (∀ x y, |v x - v y| ≤ w (dist x y)) ∧ (∀ x, |u x - v x| < δ)

/-- Subtract the same spatial constant from the function and its
approximant. Neither the tolerance nor the modulus changes. -/
theorem Near.sub_const {w : ℝ → ℝ} {δ : ℝ} {u : X → ℝ} (h : Near w δ u) (c : ℝ) :
    Near w δ (fun x => u x - c) := by
  obtain ⟨v, cv, hv, he⟩ := h
  exact ⟨fun x => v x - c, cv.sub continuous_const,
    fun x y => by simpa only [sub_sub_sub_cancel_right] using hv x y,
    fun x => by simpa only [sub_sub_sub_cancel_right] using he x⟩

/-- The same w works for the whole family and for every tolerance.
A family with a uniform Hölder bound can use each function as its own approximant. -/
def CommonModulus (P : H → X → ℝ) (S : Set H) : Prop :=
  ∃ w : ℝ → ℝ, Modulus w ∧ ∀ δ : ℝ, 0 < δ → ∀ h ∈ S, Near w δ (P h)

theorem CommonModulus.mono {S U : Set H} {P : H → X → ℝ}
    (hm : CommonModulus P S) (sub : U ⊆ S) : CommonModulus P U := by
  obtain ⟨w, hw, h⟩ := hm
  exact ⟨w, hw, fun δ hp y hy => h δ hp y (sub hy)⟩

theorem CommonModulus.of_power {P : H → X → ℝ} {S : Set H} {β C : ℝ}
    (hβ : 0 < β) (hC : 0 ≤ C) (hc : ∀ h ∈ S, Continuous (P h))
    (hh : ∀ h ∈ S, ∀ x y, |P h x - P h y| ≤ C * dist x y ^ β) :
    CommonModulus P S := by
  refine ⟨fun r => C * r ^ β, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact (continuous_const.mul (Real.continuous_rpow_const hβ.le)).continuousAt
  · simp [Real.zero_rpow hβ.ne']
  · exact fun _ hx _ _ h => mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx h hβ.le) hC
  intro δ hp h hs
  exact ⟨P h, hc h hs, hh h hs, fun _ => by simpa using hp⟩

end Kahler
