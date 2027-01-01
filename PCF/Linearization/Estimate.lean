module

public import PCF.Linearization.Energy
public import PCF.C0Estimate.ScalarComparison
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The moving-volume energy estimate, Chen–Zheng §5.5

Use the parabolic L² estimate on every initial subinterval. This allows
the term involving ∫ ‖Δv‖² to enter Grönwall's inequality directly.
Only the gradient term requires a small coefficient.
-/
@[expose] public section
noncomputable section
namespace PCF.ParabolicTheory
open MeasureTheory Set

/-- Source estimate used when the linearized equation is considered
as a heat equation with forcing f + Qv. -/
theorem pressure_source {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (Q : H →L[ℝ] H) {q : ℝ} (hq : ‖Q‖ ≤ q) (v f : H) :
    ‖f + Q v‖^2 ≤ 2 * ‖f‖^2 + 2 * q^2 * ‖v‖^2 := by
  have h := (norm_add_le f (Q v)).trans (add_le_add le_rfl ((Q.le_opNorm v).trans
    (mul_le_mul_of_nonneg_right hq (norm_nonneg _))))
  linarith only [pow_le_pow_left₀ (norm_nonneg _) h 2, sq_nonneg (‖f‖ - q * ‖v‖)]

namespace Energy

/-- A scalar spatial integral accumulated from 0 up to time t. -/
def total (f : ℝ → ℝ) (t : ℝ) := ∫ s in (0 : ℝ)..t, f s

variable {T t : ℝ} {f E G U L H : ℝ → ℝ}

@[simp] theorem total_zero (f : ℝ → ℝ) : total f 0 = 0 := by simp [total]

theorem total_deriv (h : ContinuousOn f (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (total f) (f t) (Icc 0 T) t := by
  have := Fact.mk ht
  exact intervalIntegral.integral_hasDerivWithinAt_right
    ((h.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1)
    (h.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (h t ht)

theorem total_continuous (h : ContinuousOn f (Icc 0 T)) :
    ContinuousOn (total f) (Icc 0 T) :=
  fun _ ht => (total_deriv h ht).continuousWithinAt

theorem total_interior (h : ContinuousOn f (Icc 0 T)) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (total f) (f t) t :=
  (total_deriv h (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

variable {δ B q A W : ℝ}

/-- Insert the pressure bound in Lemma 5.23. W measures the initial
value and its Laplacian, and A is the constant in that heat estimate. -/
theorem heat_with_pressure (ha : 0 ≤ A)
    (he : ContinuousOn E (Icc 0 T)) (hu : ContinuousOn U (Icc 0 T))
    (hh : ContinuousOn H (Icc 0 T))
    (source : ∀ s ∈ Icc 0 T, H s ≤ 2 * U s + 2 * q^2 * E s)
    (heat : total L t ≤ A * (total E t + total H t + W)) (ht : t ∈ Icc 0 T) :
    total L t ≤ A * ((1+2*q^2) * total E t + 2 * total U t + W) := by
  have sub : Icc (0 : ℝ) t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
  have b : total H t ≤ 2 * total U t + 2*q^2 * total E t := by
    have i (g : ℝ → ℝ) (hg : ContinuousOn g (Icc 0 T)) : IntervalIntegrable g volume 0 t :=
      (hg.mono sub).intervalIntegrable_of_Icc ht.1
    unfold total
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((i U hu).const_mul _) ((i E he).const_mul _)]
    exact intervalIntegral.integral_mono_on ht.1 (i H hh)
      (((i U hu).const_mul _).add ((i E he).const_mul _)) fun s hs => source s (sub hs)
  apply heat.trans
  apply mul_le_mul_of_nonneg_left _ ha
  linarith only [b]

/-- Integrate the differential estimate, retaining the dissipative term. -/
theorem integrate (he : ContinuousOn E (Icc 0 T)) (hg : ContinuousOn G (Icc 0 T))
    (hu : ContinuousOn U (Icc 0 T)) (hl : ContinuousOn L (Icc 0 T))
    (rate : ∀ t ∈ Ioo 0 T, ∃ d, HasDerivAt E d t ∧
      d + (2-2*δ) * G t ≤ (3/2+B+2*q) * E t + U t + 2*δ^2 * L t)
    (ht : t ∈ Icc 0 T) :
    E t + (2-2*δ)*total G t ≤ E 0 +
      ((3/2+B+2*q)*total E t + total U t + 2*δ^2 * total L t) := by
  let Y (s : ℝ) := E s + (2-2*δ)*total G s -
    ((3/2+B+2*q)*total E s + total U s + 2*δ^2*total L s)
  have cy : ContinuousOn Y (Icc 0 T) :=
    (he.add (continuousOn_const.mul (total_continuous hg))).sub
      (((continuousOn_const.mul (total_continuous he)).add (total_continuous hu)).add
        (continuousOn_const.mul (total_continuous hl)))
  have le : Y t ≤ Real.exp (0 * (t - 0)) * Y 0 := by
    apply Estimates.exp_bound_of_deriv Y ht.1 (cy.mono (Icc_subset_Icc le_rfl ht.2))
    intro s hs
    have h : s ∈ Ioo 0 T := ⟨hs.1,hs.2.trans_le ht.2⟩
    obtain ⟨d,hd,b⟩ := rate s h
    refine ⟨_, (hd.add ((total_interior hg h).const_mul (2-2*δ))).sub
      ((((total_interior he h).const_mul (3/2+B+2*q)).add (total_interior hu h)).add
        ((total_interior hl h).const_mul (2*δ^2))), ?_⟩
    rw [zero_mul]
    exact sub_nonpos.mpr b
  simpa [Y, sub_le_iff_le_add] using le

/-- A quantitative moving-volume version of (5.28)–(5.29).
The same right hand side controls the spatial L² energy at every
time and the spacetime integral of the gradient energy. -/
theorem bound (ha : 0 ≤ A) (hb : 0 ≤ B) (hq : 0 ≤ q) (hδ : δ ≤ 1/2)
    (he : ContinuousOn E (Icc 0 T)) (hg : ContinuousOn G (Icc 0 T))
    (hu : ContinuousOn U (Icc 0 T)) (hl : ContinuousOn L (Icc 0 T))
    (ng : ∀ t ∈ Icc 0 T, 0 ≤ G t) (nu : ∀ t ∈ Icc 0 T, 0 ≤ U t)
    (rate : ∀ t ∈ Ioo 0 T, ∃ d, HasDerivAt E d t ∧
      d + (2-2*δ) * G t ≤ (3/2+B+2*q) * E t + U t + 2*δ^2 * L t)
    (heat : ∀ t ∈ Icc 0 T,
      total L t ≤ A * ((1+2*q^2)*total E t + 2*total U t + W))
    (ht : t ∈ Icc 0 T) :
    E t + total G t ≤
      Real.exp ((3/2+B+2*q+2*δ^2*A*(1+2*q^2))*t) *
        (E 0 + (1+4*δ^2*A)*total U T + 2*δ^2*A*W) := by
  let c := 3/2+B+2*q+2*δ^2*A*(1+2*q^2)
  let b := E 0 + (1+4*δ^2*A)*total U T + 2*δ^2*A*W
  have hc : 0 ≤ c := by unfold c; positivity
  have n (s) (hs : s ∈ Icc 0 T) : 0 ≤ total G s :=
    intervalIntegral.integral_nonneg hs.1 (fun x hx => ng x ⟨hx.1,hx.2.trans hs.2⟩)
  have le (s) (hs : s ∈ Icc 0 T) : E s + total G s ≤ b + c * total E s := by
    have k : total U s ≤ total U T :=
      intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
        ((ae_restrict_mem measurableSet_Ioc).mono fun x hx => nu x (Ioc_subset_Icc_self hx))
        (hu.intervalIntegrable_of_Icc (hs.1.trans hs.2))
    unfold b c
    linarith only [integrate he hg hu hl rate hs,
      mul_le_mul_of_nonneg_left (heat s hs) (show 0 ≤ 2*δ^2 by positivity),
      mul_le_mul_of_nonneg_left k (show 0 ≤ 1+4*δ^2*A by positivity),
      mul_le_mul_of_nonneg_right hδ (n s hs)]
  let Y (s) := b + c * total E s
  have cy : ContinuousOn Y (Icc 0 T) :=
    continuousOn_const.add (continuousOn_const.mul (total_continuous he))
  have g : Y t ≤ Real.exp (c * (t - 0)) * Y 0 := by
    apply Estimates.exp_bound_of_deriv Y ht.1 (cy.mono (Icc_subset_Icc le_rfl ht.2))
    intro s hs
    have h : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans_le ht.2⟩
    have p := Ioo_subset_Icc_self h
    exact ⟨_, ((total_interior he h).const_mul c).const_add b,
      mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right (n s p)).trans (le s p)) hc⟩
  apply (le t ht).trans
  simpa [Y] using g

end Energy
end PCF.ParabolicTheory
