module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Sharp one-dimensional comparison for affine Kähler segments

Write y for the mean along the segment and q for its negative derivative.
A lower bound of order n−1 for q on every subsegment implies a bound
of order n on the drop of y there. Integrating the two endpoint bounds
gives both Aubin inequalities. Comparing q directly with its final value
gives the endpoint Dirichlet estimate.
-/
@[expose] public section
noncomputable section
namespace Kahler.Aubin
open Set MeasureTheory

variable {n : ℕ} {y q : ℝ → ℝ}

/-- Scaling on subintervals of the unit segment. -/
def Scaling (n : ℕ) (q : ℝ → ℝ) : Prop :=
  ∀ ⦃s t θ : ℝ⦄, s ∈ Icc 0 1 → t ∈ Icc 0 1 → 0 ≤ θ →
    θ * t ≤ s → θ * (1 - t) ≤ 1 - s → θ ^ (n - 1) * q t ≤ q s

private theorem decreasing {z dz : ℝ → ℝ} (c : ContinuousOn z (Icc 0 1))
    (d : ∀ t ∈ Ioo 0 1, HasDerivAt z (dz t) t) (h : ∀ t ∈ Ioo 0 1, dz t ≤ 0) :
    AntitoneOn z (Icc 0 1) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) c ?_ ?_ <;> rw [interior_Icc]
  · exact fun t ht => (d t ht).differentiableAt.differentiableWithinAt
  · exact fun t ht => (d t ht).deriv.le.trans (h t ht)

variable (hn : 0 < n) (c : ContinuousOn y (Icc 0 1))
  (d : ∀ t ∈ Ioo 0 1, HasDerivAt y (-q t) t) (h : Scaling n q)
include hn c d h

theorem scaled_drop {a θ : ℝ} (ha : 0 ≤ a) (ht : 0 < θ) (hb : a + θ ≤ 1) :
    θ ^ n * (y 0 - y 1) ≤ y a - y (a + θ) := by
  let f := fun t => a + θ * t
  have fc : MapsTo f (Icc 0 1) (Icc 0 1) :=
    fun _ hu => ⟨add_nonneg ha (mul_nonneg ht.le hu.1),
      (add_le_add_right (mul_le_of_le_one_right ht.le hu.2) a).trans hb⟩
  have fo : MapsTo f (Ioo 0 1) (Ioo 0 1) :=
    fun _ hu => ⟨add_pos_of_nonneg_of_pos ha (mul_pos ht hu.1),
      (add_lt_add_right (mul_lt_of_lt_one_right ht hu.2) a).trans_le hb⟩
  have df (t) : HasDerivAt f θ t := by
    simpa only [mul_one] using (((hasDerivAt_id' t).const_mul θ).const_add a)
  have cf : Continuous f := continuous_const.add (continuous_const.mul continuous_id)
  have m : AntitoneOn (fun t => y (f t) - θ ^ n * y t) (Icc 0 1) := by
    refine decreasing (dz := fun t => -q (f t) * θ - θ ^ n * -q t)
      ((c.comp cf.continuousOn fc).sub (continuousOn_const.mul c))
      (fun t hu => ((d _ (fo hu)).comp t (df t)).sub ((d _ hu).const_mul _)) ?_
    intro t hu
    have e := h (fc (Ioo_subset_Icc_self hu)) (Ioo_subset_Icc_self hu) ht.le
      (le_add_of_nonneg_left ha) (by unfold f; linarith)
    have ep : θ * θ ^ (n - 1) = θ ^ n := by rw [← pow_succ', Nat.sub_add_cancel hn]
    have p := mul_le_mul_of_nonneg_left e ht.le
    rw [← mul_assoc, ep] at p
    linarith only [p]
  have e := m (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  simp only [f, mul_zero, add_zero, mul_one] at e
  linarith only [e]

theorem endpoint_drop {s : ℝ} (hs : s ∈ Icc 0 1) :
    y 1 + q 1 / n - q 1 / n * s ^ n ≤ y s := by
  have m : AntitoneOn (fun t => y t + q 1 / n * t ^ n) (Icc 0 1) := by
    refine decreasing (dz := fun t => -q t + q 1 / n * (n * t ^ (n-1) * 1))
      (c.add (continuousOn_const.mul (continuousOn_id.pow n)))
      (fun t ht => (d t ht).add (((hasDerivAt_id' t).pow n).const_mul _)) ?_
    intro t ht
    have e := h (Ioo_subset_Icc_self ht) (right_mem_Icc.mpr zero_le_one) ht.1.le
      (by rw [mul_one]) (by rw [sub_self, mul_zero]; exact sub_nonneg.mpr ht.2.le)
    rw [mul_one, ← mul_assoc, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')]
    linarith only [e]
  have e := m hs (right_mem_Icc.mpr zero_le_one) hs.2
  simp only [one_pow, mul_one] at e
  linarith only [e]

omit hn c d h in
private theorem affine_integral (a b : ℝ) (n : ℕ) :
    (∫ t in (0:ℝ)..1, a - b * t ^ n) = a - b / (n + 1) := by
  have cc : Continuous (fun t : ℝ => b * t ^ n) := continuous_const.mul (continuous_id'.pow n)
  rw [intervalIntegral.integral_sub intervalIntegrable_const (cc.intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_pow]
  simp [div_eq_mul_inv]

omit hn c d h in
private theorem integrable {f : ℝ → ℝ} (cf : ContinuousOn f (Icc 0 1)) :
    IntervalIntegrable f volume 0 1 :=
  (show ContinuousOn f (uIcc 0 1) by rwa [uIcc_of_le zero_le_one]).intervalIntegrable

theorem comparison :
    let e := ∫ t in (0:ℝ)..1, y t
    y 0 - e ≤ n * (e - y 1) ∧ e - y 1 ≤ n * (y 0 - e) ∧
    q 1 ≤ (n + 1 : ℝ) * (e - y 1) := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have np := add_pos hn' zero_lt_one
  have i (a b : ℝ) : IntervalIntegrable (fun t => a - b * t ^ n) volume 0 1 :=
    (continuous_const.sub (continuous_const.mul (continuous_id'.pow n))).intervalIntegrable _ _
  have ic := integrable c
  have rev : IntervalIntegrable (fun t => y (1 - t)) volume 0 1 := by
    apply integrable
    exact c.comp (f := fun t => 1 - t) (continuous_const.sub continuous_id').continuousOn
      (fun _ ht => ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩)
  refine ⟨?_, ?_, ?_⟩
  · have e := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one (i (y 1) (y 1 - y 0)) rev
      (fun t ht => by
        have z := scaled_drop hn c d h (sub_nonneg.mpr ht.2.le) ht.1 (by linarith)
        rw [sub_add_cancel] at z
        linarith only [z])
    simp only [affine_integral, intervalIntegral.integral_comp_sub_left,
      sub_self, sub_zero] at e
    field_simp at e
    linarith only [e]
  · have e := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one ic (i (y 0) (y 0 - y 1))
      (fun t ht => by
        have z := scaled_drop hn c d h (le_refl 0) ht.1 (by linarith [ht.2])
        rw [zero_add] at z
        linarith only [z])
    rw [affine_integral] at e
    field_simp at e
    linarith only [e]
  · have e := intervalIntegral.integral_mono_on zero_le_one
      (i (y 1 + q 1 / n) (q 1 / n)) ic (fun _ ht => endpoint_drop hn c d h ht)
    rw [affine_integral] at e
    have e' : q 1 / (n + 1) ≤ (∫ t in (0:ℝ)..1, y t) - y 1 := by
      have identity : q 1 / n - q 1 / n / (n + 1) = q 1 / (n + 1) := by
        field_simp
        ring
      linarith only [identity, e]
    rw [mul_comm]
    exact (div_le_iff₀ np).mp e'

end Kahler.Aubin
