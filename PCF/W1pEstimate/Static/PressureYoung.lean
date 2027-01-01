module

public import PCF.W1pEstimate.Static.Moment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The two powers in the pressure test

Cheng–Tian, arXiv:2603.19405v1, pp. 33–34 and 43–44. The same
absorption handles both the first-order term uᵖ z and the second-order
term uᵖ⁻¹ E z². Here E is the exponential weight, u = E |∇P|² and z
is either 1 + tr or |∇F|². We use a two-case proof of the scaled Young
bound to keep the constants explicit, including at zeros of u.
-/

@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.Static
namespace Pressure
open MeasureTheory
export PCF.ContinuationEstimates.Pressure (moment moment_nonneg moment_mono integrable_pow)

variable {p A B η u z E : ℝ}

/-- Cost for absorbing both terms, with no restriction on the size of η. -/
def cost (p A η : ℝ) : ℝ := 3 * A * (1 + 3 * A / η) ^ p

theorem cost_nonneg (hA : 0 ≤ A) (hη : 0 < η) : 0 ≤ cost p A η :=
  mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _)

private theorem two_terms {v : ℝ} (hp : 1 < p) (hu : 0 ≤ u) (hz : 0 ≤ z)
    (huv : u ≤ v) (hzv : z ≤ v) (hE : E ≤ 2) :
    u ^ p * z + u ^ (p - 1) * E * z ^ 2 ≤ 3 * v ^ p * z := by
  have hv : 0 ≤ v := hz.trans hzv
  have hid : v ^ (p - 1) * v = v ^ p := by
    rw [← Real.rpow_add_one' hv (by linarith : p - 1 + 1 ≠ 0), sub_add_cancel]
  have h₁ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hu huv (by linarith : 0 ≤ p)) hz
  have h₂ : u ^ (p - 1) * E * z ^ 2 ≤ 2 * (v ^ p * z) := by
    calc
      _ ≤ u ^ (p - 1) * 2 * z ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE
          (Real.rpow_nonneg hu _)) (sq_nonneg _)
      _ = 2 * (u ^ (p - 1) * z * z) := by ring
      _ ≤ 2 * (v ^ (p - 1) * v * z) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul (Real.rpow_le_rpow hu huv (sub_nonneg.mpr hp.le))
            hzv hz (Real.rpow_nonneg hv _)) hz) (by norm_num)
      _ = _ := by rw [hid]
  linarith only [h₁, h₂]

/-- A scaled version of the estimates following (4.146) and (4.198). -/
theorem young (hp : 1 < p) (hA : 0 ≤ A) (hη : 0 < η) (hu : 0 ≤ u) (hz : 0 ≤ z)
    (hE : E ≤ 2) :
    A * (u ^ p * z + u ^ (p - 1) * E * z ^ 2) ≤
      η * u ^ (p + 1) + cost p A η * z ^ (p + 1) := by
  let D := 1 + 3 * A / η
  have hD : 1 ≤ D := le_add_of_nonneg_right (by positivity)
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have hzD : z ≤ D * z := le_mul_of_one_le_left hz hD
  rcases le_total u (D * z) with h | h
  · apply le_add_of_nonneg_left (mul_nonneg hη.le (Real.rpow_nonneg hu _)) |>.trans'
    apply (mul_le_mul_of_nonneg_left (two_terms hp hu hz h hzD hE) hA).trans
    rw [Real.mul_rpow hD₀ hz, Real.rpow_add_one' hz (by linarith : p + 1 ≠ 0)]
    unfold cost D
    exact le_of_eq (by ring)
  · apply le_add_of_nonneg_right (mul_nonneg (cost_nonneg hA hη) (Real.rpow_nonneg hz _))
      |>.trans'
    apply (mul_le_mul_of_nonneg_left (two_terms hp hu hz le_rfl (hzD.trans h) hE) hA).trans
    have hAz : 3 * A * z ≤ η * u := by
      rw [← div_le_iff₀' hη, mul_div_right_comm]
      exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hz).trans h
    rw [Real.rpow_add_one' hu (by linarith : p + 1 ≠ 0)]
    linarith only [mul_le_mul_of_nonneg_left hAz (Real.rpow_nonneg hu p)]

variable {X : Type*} [MeasurableSpace X]

def first (μ : Measure X) (p : ℝ) (u z : X → ℝ) : ℝ :=
  ∫ x, (u x) ^ p * z x ∂μ

def second (μ : Measure X) (p : ℝ) (u E z : X → ℝ) : ℝ :=
  ∫ x, (u x) ^ (p - 1) * E x * (z x) ^ 2 ∂μ

def mixed (μ : Measure X) (p : ℝ) (u E z f : X → ℝ) : ℝ :=
  ∫ x, (u x) ^ (p - 1) * E x * (z x * f x) ∂μ

variable [TopologicalSpace X] [CompactSpace X] [BorelSpace X]
  {μ : Measure X} [IsFiniteMeasure μ] {U W Z F : X → ℝ}

theorem integrable {g : X → ℝ} (h : Continuous g) : Integrable g μ :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [MeasurableSpace X] [CompactSpace X] [BorelSpace X] in
theorem pow_cont {g : X → ℝ} (h : Continuous g) {q : ℝ} (hq : 0 ≤ q) :
    Continuous (fun x => g x ^ q) :=
  h.rpow_const (fun _ => .inr hq)

theorem integral_young (hp : 1 < p) (hA : 0 ≤ A) (hη : 0 < η)
    (cu : Continuous U) (cw : Continuous W) (cz : Continuous Z)
    (hu : ∀ x, 0 ≤ U x) (hz : ∀ x, 0 ≤ Z x) (hE : ∀ x, W x ≤ 2) :
    A * (first μ p U Z + second μ p U W Z) ≤
      η * moment μ (p + 1) U + cost p A η * moment μ (p + 1) Z := by
  have hi : Integrable (fun x => U x ^ p * Z x) μ :=
    integrable ((pow_cont cu (by linarith : 0 ≤ p)).mul cz)
  have hj : Integrable (fun x => U x ^ (p - 1) * W x * Z x ^ 2) μ :=
    integrable (((pow_cont cu (sub_nonneg.mpr hp.le)).mul cw).mul (cz.pow 2))
  have hc : 0 ≤ p + 1 := by linarith
  have hk := (integrable_pow (μ := μ) cu hc).const_mul η
  have hl := (integrable_pow (μ := μ) cz hc).const_mul (cost p A η)
  have h := integral_mono ((hi.add hj).const_mul A) (hk.add hl)
    (fun x => young hp hA hη (hu x) (hz x) (hE x))
  simp only [Pi.add_apply] at h
  rw [integral_const_mul, integral_add hi hj, integral_add hk hl, integral_const_mul,
    integral_const_mul] at h
  exact h

/-- The mixed term of (4.198) is bounded by the two pure second terms. -/
theorem mixed_le (hp : 1 < p) (cu : Continuous U) (cw : Continuous W)
    (cz : Continuous Z) (cf : Continuous F) (hu : ∀ x, 0 ≤ U x) (hw : ∀ x, 0 ≤ W x) :
    mixed μ p U W Z F ≤ second μ p U W Z + second μ p U W F := by
  have c := (pow_cont cu (sub_nonneg.mpr hp.le)).mul cw
  have hz : Integrable (fun x => U x ^ (p - 1) * W x * Z x ^ 2) μ :=
    integrable (c.mul (cz.pow 2))
  have hf : Integrable (fun x => U x ^ (p - 1) * W x * F x ^ 2) μ :=
    integrable (c.mul (cf.pow 2))
  unfold mixed second
  rw [← integral_add hz hf]
  apply integral_mono (integrable (c.mul (cz.mul cf))) (hz.add hf)
  intro x
  change U x ^ (p - 1) * W x * (Z x * F x) ≤
    U x ^ (p - 1) * W x * Z x ^ 2 + U x ^ (p - 1) * W x * F x ^ 2
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Real.rpow_nonneg (hu x) _) (hw x))
  linarith only [sq_nonneg (Z x - F x), sq_nonneg (Z x), sq_nonneg (F x)]

end Pressure
end PCF.ContinuationEstimates.Static
