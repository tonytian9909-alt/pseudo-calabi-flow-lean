module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

/-!
# Scalar comparison and decay on overlapping time intervals

Tian–Zheng, arXiv:2612.44063v1, Theorem 6.2 and Proposition 6.7.
Fix p > 1. The real-valued function `logI` represents the logarithm of (6.14).
Each window uses one fixed pullback. Only a one-sided bound on the change of
the logarithmic moment is needed when switching to the next pullback.
-/

@[expose] public section

namespace PCF.Estimates

/-- Scalar comparison used twice in §6.2. A positive rate allows growth in
(6.18), and the negative rate -A gives the contraction needed in (6.25).
Only interior derivatives are required. -/
theorem exp_bound_of_deriv (f : ℝ → ℝ) {b s t : ℝ} (hst : s ≤ t)
    (hcont : ContinuousOn f (Set.Icc s t))
    (hderiv : ∀ x ∈ Set.Ioo s t, ∃ d, HasDerivAt f d x ∧ d ≤ b * f x) :
    f t ≤ Real.exp (b * (t - s)) * f s := by
  let u := fun x => Real.exp (b * (t - x)) * f x
  have hu : ContinuousOn u (Set.Icc s t) :=
    (continuous_const.mul (continuous_const.sub continuous_id)).rexp.continuousOn.mul hcont
  have hdu : ∀ x ∈ interior (Set.Icc s t), DifferentiableAt ℝ u x ∧ deriv u x ≤ 0 := by
    rw [interior_Icc]
    intro x hx
    obtain ⟨d, hd, hle⟩ := hderiv x hx
    have hfactor := (((hasDerivAt_id' x).const_sub t).const_mul b).exp
    have hu' : HasDerivAt u
        (Real.exp (b * (t - x)) * (b * -1) * f x + Real.exp (b * (t - x)) * d) x :=
      hfactor.mul hd
    refine ⟨hu'.differentiableAt, ?_⟩
    rw [hu'.deriv]
    linarith only [mul_le_mul_of_nonneg_left hle (Real.exp_pos (b * (t - x))).le]
  have hanti := antitoneOn_of_deriv_nonpos (convex_Icc s t) hu
    (fun x hx => (hdu x hx).1.differentiableWithinAt) (fun x hx => (hdu x hx).2)
  simpa only [u, sub_self, mul_zero, Real.exp_zero, one_mul] using
    hanti (Set.left_mem_Icc.mpr hst) (Set.right_mem_Icc.mpr hst) hst

/-- The comparison (6.17) and differential inequality (6.18) yield (6.16)
for the sum S of the J-functional and the entropy. -/
theorem entropy_growth_of_deriv (S Y : ℝ → ℝ) {C s t : ℝ}
    (hst : s ≤ t) (hcont : ContinuousOn Y (Set.Icc s t))
    (hderiv : ∀ x ∈ Set.Ioo s t, ∃ d, HasDerivAt Y d x ∧ d ≤ C * Y x)
    (hs : Y s ≤ C * (1 + S s)) (ht : 1 + S t ≤ Y t) :
    S t ≤ C * Real.exp (C * (t - s)) * (1 + S s) := by
  have h := exp_bound_of_deriv Y hst hcont hderiv
  linarith only [ht, h, mul_le_mul_of_nonneg_left hs (Real.exp_pos (C * (t - s))).le]

/-- Integrate (6.25) by shifting the logarithmic moment by C/A. This is
(6.15) with the factor 1/A kept explicit. -/
theorem logMoment_decay_of_deriv (logI : ℝ → ℝ) {A C s t : ℝ}
    (hA : 0 < A) (hst : s ≤ t) (hcont : ContinuousOn logI (Set.Icc s t))
    (hderiv : ∀ x ∈ Set.Ioo s t, ∃ d, HasDerivAt logI d x ∧ d ≤ C - A * logI x) :
    logI t ≤ Real.exp (-A * (t - s)) * logI s + C / A * (1 - Real.exp (-A * (t - s))) := by
  have h := exp_bound_of_deriv (fun x => logI x - C / A) (b := -A) hst
    (hcont.sub continuousOn_const) (by
      intro x hx
      obtain ⟨d, hd, hle⟩ := hderiv x hx
      refine ⟨d, hd.sub_const _, ?_⟩
      linarith only [hle, div_mul_cancel₀ C hA.ne'])
  linarith only [h]

theorem decay_le_of_le {A t C x B : ℝ}
    (hA : 0 < A) (ht : 0 ≤ t) (hx : x ≤ B) (hC : C ≤ B) :
    Real.exp (-A * t) * x + C * (1 - Real.exp (-A * t)) ≤ B := by
  have he := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hA.le) ht)
  linarith only [mul_le_mul_of_nonneg_left hx (Real.exp_pos (-A * t)).le,
    mul_le_mul_of_nonneg_right hC (sub_nonneg.mpr he)]

/-- Apply (6.15) with initial time 0. The bound depends only on the initial
logarithmic moment and the equilibrium constant C. -/
theorem logMoment_finite_bound (logI : ℝ → ℝ) {A C T : ℝ} (hA : 0 < A)
    (hdecay : ∀ t : ℝ, 0 ≤ t → t < T →
      logI t ≤ Real.exp (-A * t) * logI 0 + C * (1 - Real.exp (-A * t))) :
    ∃ B : ℝ, ∀ t : ℝ, 0 ≤ t → t < T → logI t ≤ B := by
  refine ⟨max (logI 0) C, fun t ht hT => (hdecay t ht hT).trans ?_⟩
  exact decay_le_of_le hA ht (le_max_left _ _) (le_max_right _ _)

/-- A one-sided jump of at most D at each step shifts the equilibrium from C
to C + D/(1-r). The initial value keeps its exact weight rʲ. -/
theorem discrete_contraction_bound (x : ℕ → ℝ) {r C D : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (hstep : ∀ j, x (j + 1) ≤ D + (r * x j + C * (1 - r))) (j : ℕ) :
    x j ≤ r ^ j * x 0 + (C + D / (1 - r)) * (1 - r ^ j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ]
    have hD := div_mul_cancel₀ D (sub_pos.mpr hr').ne'
    exact (hstep j).trans (by linarith only [hD, mul_le_mul_of_nonneg_left ih hr])

/-- With no positive jump, decay toward the original equilibrium persists. -/
theorem discrete_contraction_no_jump (x : ℕ → ℝ) {r C : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (hstep : ∀ j, x (j + 1) ≤ r * x j + C * (1 - r)) (j : ℕ) :
    x j ≤ r ^ j * x 0 + C * (1 - r ^ j) := by
  simpa using discrete_contraction_bound x (C := C) (D := 0) hr hr'
    (fun j => by simpa using hstep j) j

/-- A window may start at any origin, with length L and stride Δ in (0,L].
The bound holds on every window, including its part after the next switch.
No absolute bound on the jumps is assumed. -/
theorem logMoment_windows (logI : ℕ → ℝ → ℝ) (start : ℕ → ℝ)
    {A C D Δ L : ℝ} (hA : 0 < A) (hΔ : 0 < Δ) (hL : Δ ≤ L)
    (hstart : ∀ j, start (j + 1) = start j + Δ)
    (hdecay : ∀ j t, start j ≤ t → t ≤ start j + L →
      logI j t ≤ Real.exp (-A * (t - start j)) * logI j (start j) +
        C * (1 - Real.exp (-A * (t - start j))))
    (hjump : ∀ j, logI (j + 1) (start (j + 1)) ≤ D + logI j (start (j + 1))) :
    ∀ j t, start j ≤ t → t ≤ start j + L →
      logI j t ≤ max (max (logI 0 (start 0)) C) (C + D / (1 - Real.exp (-A * Δ))) := by
  let r := Real.exp (-A * Δ)
  let x := fun j => logI j (start j)
  let B := max (max (x 0) C) (C + D / (1 - r))
  have hr : 0 ≤ r := (Real.exp_pos _).le
  have hr' : r < 1 := Real.exp_lt_one_iff.mpr
    (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hA) hΔ)
  have hstep : ∀ j, x (j + 1) ≤ D + (r * x j + C * (1 - r)) := by
    intro j
    apply (hjump j).trans
    rw [hstart]
    have h := hdecay j (start j + Δ) (le_add_of_nonneg_right hΔ.le)
      (add_le_add le_rfl hL)
    rw [add_sub_cancel_left] at h
    exact add_le_add le_rfl h
  have hx : x 0 ≤ B := (le_max_left _ _).trans (le_max_left _ _)
  have hC : C ≤ B := (le_max_right _ _).trans (le_max_left _ _)
  have hlim : C + D / (1 - r) ≤ B := le_max_right _ _
  intro j t h₁ h₂
  apply (hdecay j t h₁ h₂).trans
  refine decay_le_of_le hA (sub_nonneg.mpr h₁) ?_ hC
  apply (discrete_contraction_bound x hr hr' hstep j).trans
  have hpow : r ^ j ≤ 1 := pow_le_one₀ hr hr'.le
  linarith only [mul_le_mul_of_nonneg_left hx (pow_nonneg hr j),
    mul_le_mul_of_nonneg_right hlim (sub_nonneg.mpr hpow)]

/-- The specialization of the preceding bound to [j,j+2] and unit stride
used in Proposition 6.7, with (6.15) and the logarithmic form of (6.30). -/
theorem logMoment_window_bound (logI : ℕ → ℝ → ℝ) {A C D : ℝ} (hA : 0 < A)
    (hdecay : ∀ j : ℕ, ∀ t : ℝ, (j : ℝ) ≤ t → t ≤ (j : ℝ) + 2 →
      logI j t ≤ Real.exp (-A * (t - (j : ℝ))) * logI j j +
        C * (1 - Real.exp (-A * (t - (j : ℝ)))))
    (hjump : ∀ j : ℕ, logI (j + 1) ((j : ℝ) + 1) ≤ D + logI j ((j : ℝ) + 1)) :
    ∃ B : ℝ, ∀ j : ℕ, ∀ t : ℝ, (j : ℝ) ≤ t → t ≤ (j : ℝ) + 2 → logI j t ≤ B := by
  refine ⟨_, logMoment_windows logI (fun j => (j : ℝ)) (C := C) (D := D)
    (Δ := 1) (L := 2) hA zero_lt_one (by norm_num) Nat.cast_succ hdecay ?_⟩
  simpa only [Nat.cast_succ] using hjump

end PCF.Estimates
