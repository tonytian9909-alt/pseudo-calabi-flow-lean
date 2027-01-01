module

public import PCF.Stability.StabilityDecay
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Integrating the speed in fixed coordinates

Integrating from s to t gives a bounded displacement, while integrating
from t to infinity gives a decaying error.
-/
@[expose] public section
namespace PCF.ParabolicTheory.Stability
open Set Filter
open scoped Topology

variable {s c C t u : ℝ} {f v : ℝ → ℝ}

private theorem upper_displacement (hc : 0 < c) (hu : t ≤ u)
    (cont : ContinuousOn f (Icc t u))
    (deriv : ∀ x ∈ Ioo t u, HasDerivAt f (v x) x)
    (bound : ∀ x ∈ Ioo t u, v x ≤ C * Real.exp (-c*(x-s))) :
    f u - f t ≤ C/c * (Real.exp (-c*(t-s)) - Real.exp (-c*(u-s))) := by
  let w (x : ℝ) := C/c * Real.exp (-c*(x-s))
  have hw (x : ℝ) : HasDerivAt w (-(C * Real.exp (-c*(x-s)))) x := by
    have d := ((((hasDerivAt_id' x).sub_const s).const_mul (-c)).exp.const_mul (C/c))
    convert d using 1
    field_simp
  have anti : AntitoneOn (fun x => f x + w x) (Icc t u) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun x => v x + -(C * Real.exp (-c*(x-s)))) (convex_Icc t u)
      (cont.add (continuous_iff_continuousAt.mpr fun x => (hw x).continuousAt).continuousOn) ?_ ?_
    · rw [interior_Icc]
      exact fun x hx => ((deriv x hx).add (hw x)).hasDerivWithinAt
    · rw [interior_Icc]
      exact fun x hx => by simpa only [sub_eq_add_neg] using sub_nonpos.mpr (bound x hx)
  have h := anti (left_mem_Icc.mpr hu) (right_mem_Icc.mpr hu) hu
  dsimp only [w] at h
  linarith only [h]

/-- Retain both endpoints before dropping the nonnegative final tail. -/
theorem displacement_on (hc : 0 < c) (hC : 0 ≤ C) (hu : t ≤ u)
    (cont : ContinuousOn f (Icc t u))
    (deriv : ∀ x ∈ Ioo t u, HasDerivAt f (v x) x)
    (bound : ∀ x ∈ Ioo t u, |v x| ≤ C * Real.exp (-c*(x-s))) :
    |f u - f t| ≤ C/c * Real.exp (-c*(t-s)) := by
  have h₁ := upper_displacement hc hu cont deriv
    (fun x hx => (abs_le.mp (bound x hx)).2)
  have h₂ := upper_displacement (v := fun x => -(v x)) hc hu cont.neg
    (fun x hx => (deriv x hx).neg) (fun x hx => (neg_le_abs _).trans (bound x hx))
  have le : C/c * (Real.exp (-c*(t-s)) - Real.exp (-c*(u-s))) ≤ C/c * Real.exp (-c*(t-s)) :=
    mul_le_mul_of_nonneg_left (sub_le_self _ (Real.exp_pos _).le) (div_nonneg hC hc.le)
  simp only [Pi.neg_apply] at h₂
  exact abs_le.mpr ⟨by linarith only [h₂, le], h₁.trans le⟩

theorem displacement (hc : 0 < c) (hC : 0 ≤ C) (ht : s ≤ t) (hu : t ≤ u)
    (cont : ContinuousOn f (Ici s))
    (deriv : ∀ x, s < x → HasDerivAt f (v x) x)
    (bound : ∀ x, s < x → |v x| ≤ C * Real.exp (-c*(x-s))) :
    |f u - f t| ≤ C/c * Real.exp (-c*(t-s)) := by
  exact displacement_on hc hC hu (cont.mono (fun _ h => ht.trans h.1))
    (v := v) (fun _ h => deriv _ (ht.trans_lt h.1)) (fun _ h => bound _ (ht.trans_lt h.1))

/-- Interpolating against a decaying energy divides the exponent by four.
All quantities are taken at one time, so this applies before any continuation. -/
theorem fourth_decay {a z D B A : ℝ} (hB : 0 < B) (ha : 0 < A)
    (init : D ≤ B^4/A) (bound : |z|^4 ≤ A * (D * Real.exp (-c*a))) :
    |z| ≤ B * Real.exp (-(c/4)*a) := by
  apply le_of_pow_le_pow_left₀ (by decide : (4 : ℕ) ≠ 0) (by positivity)
  rw [← mul_assoc] at bound
  rw [mul_pow, ← Real.exp_natCast_mul, show (↑(4:ℕ) : ℝ) * (-(c/4)*a) = -c*a by
    norm_num; ring]
  exact bound.trans (mul_le_mul_of_nonneg_right ((le_div_iff₀' ha).mp init) (Real.exp_pos _).le)

theorem decay_limit (hc : 0 < c) (s : ℝ) :
    Tendsto (fun t : ℝ => Real.exp (-c*(t-s))) atTop (𝓝 0) := by
  simp only [sub_eq_add_neg]
  exact Real.tendsto_exp_atBot.comp ((tendsto_atTop_add_const_right atTop (-s)
    tendsto_id).const_mul_atTop_of_neg (neg_lt_zero.mpr hc))

theorem Damped.tendsto (h : Damped f s c) (hc : 0 < c)
    (nn : ∀ t, s ≤ t → 0 ≤ f t) : Tendsto f atTop (𝓝 0) := by
  have hlim := (decay_limit hc s).const_mul (f s)
  rw [mul_zero] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    ((eventually_ge_atTop s).mono nn) ((eventually_ge_atTop s).mono (fun _ ht => h.bound ht))

variable {X : Type*} {ψ v' : ℝ → X → ℝ}

/-- One scalar speed estimate per spatial point, with a uniform coefficient. -/
structure Speed (ψ v : ℝ → X → ℝ) (s c C : ℝ) : Prop where
  positive : 0 < c
  nonneg : 0 ≤ C
  continuous : ∀ x, ContinuousOn (fun t => ψ t x) (Ici s)
  derivative : ∀ x t, s < t → HasDerivAt (fun u => ψ u x) (v t x) t
  bound : ∀ t, s < t → ∀ x, |v t x| ≤ C * Real.exp (-c*(t-s))

namespace Speed
variable (h : Speed ψ v' s c C)
include h

theorem bounded {B : ℝ} (start : ∀ x, |ψ s x| ≤ B) (ht : s ≤ t) (x : X) :
    |ψ t x| ≤ C/c + B := by
  have h₁ := displacement h.positive h.nonneg le_rfl ht (h.continuous x)
    (v := fun u => v' u x) (h.derivative x) (fun u hu => h.bound u hu x)
  simp only [sub_self, mul_zero, Real.exp_zero, mul_one] at h₁
  linarith only [abs_sub_abs_le_abs_sub (ψ t x) (ψ s x), h₁, start x]

/-- Any pointwise cluster point gives a uniform-in-space estimate for
the entire trajectory. Neither a convergent gauge nor a time derivative
of that gauge is involved. -/
theorem tail {l : X → ℝ} {ι : Type*} {F : Filter ι} [F.NeBot] {σ : ι → ℝ}
    (late : Tendsto σ F atTop)
    (lim : ∀ x, Tendsto (fun i => ψ (σ i) x) F (𝓝 (l x))) (ht : s ≤ t) (x : X) :
    |ψ t x - l x| ≤ C/c * Real.exp (-c*(t-s)) := by
  rw [abs_sub_comm]
  apply le_of_tendsto ((lim x).sub_const (ψ t x)).abs
  exact (late.eventually (eventually_ge_atTop t)).mono fun _ hu =>
    displacement h.positive h.nonneg ht hu (h.continuous x)
      (v := fun u => v' u x) (h.derivative x) (fun a ha => h.bound a ha x)

end Speed
end PCF.ParabolicTheory.Stability
