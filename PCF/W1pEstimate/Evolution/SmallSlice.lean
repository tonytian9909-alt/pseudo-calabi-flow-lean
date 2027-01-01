module

public import Kahler.Moment

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Linarith

/-! # Spatial moments for Cheng–Tian §4.2

The moving volume is an arbitrary finite Borel measure on a compact space.
Its total mass need not be one. All gradient fields below are magnitudes.
-/

@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.SmallF
open MeasureTheory Set

/-- Data on a single time slice. In PCF, μ is ωφⁿ and tr is tr_φ ω₀. -/
structure Slice (X : Type*) [MeasurableSpace X] [TopologicalSpace X] where
  μ : Measure X
  finite : IsFiniteMeasure μ
  F : X → ℝ
  gradF : X → ℝ
  gradP : X → ℝ
  tr : X → ℝ
  contF : Continuous F
  contGradF : Continuous gradF
  contGradP : Continuous gradP
  contTr : Continuous tr
  gradF_nonneg : ∀ x, 0 ≤ gradF x
  gradP_nonneg : ∀ x, 0 ≤ gradP x
  tr_nonneg : ∀ x, 0 ≤ tr x

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X]

namespace Slice
variable (s : Slice X)

/-- Weighted gradient square in (4.205). -/
def u (K : ℝ) (x : X) : ℝ := Real.exp (K * s.F x ^ 2) * s.gradF x ^ 2

def moment (K p : ℝ) : ℝ := Kahler.moment s.μ p (s.u K)

def raw (q : ℝ) : ℝ := Kahler.moment s.μ q s.gradF

def gradNorm (q : ℝ) : ℝ := s.raw q ^ q⁻¹

def traceMoment (r : ℝ) : ℝ := Kahler.moment s.μ r (fun x => 1 + s.tr x)

def pressureMoment (r : ℝ) : ℝ := Kahler.moment s.μ r (fun x => s.gradP x ^ 2)

theorem u_nonneg (K : ℝ) (x : X) : 0 ≤ s.u K x :=
  mul_nonneg (Real.exp_pos _).le (sq_nonneg _)

theorem u_cont (K : ℝ) : Continuous (s.u K) :=
  (continuous_const.mul (s.contF.pow 2)).rexp.mul (s.contGradF.pow 2)

theorem moment_nonneg (K p : ℝ) : 0 ≤ s.moment K p :=
  Kahler.moment_nonneg _ _ (s.u_nonneg K)

theorem raw_nonneg (q : ℝ) : 0 ≤ s.raw q :=
  Kahler.moment_nonneg _ _ s.gradF_nonneg

variable [CompactSpace X] [OpensMeasurableSpace X]

theorem integrable {f : X → ℝ} (h : Continuous f) : Integrable f s.μ := by
  let := s.finite
  exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

theorem integrable_power {f : X → ℝ} {r : ℝ} (h : Continuous f) (hr : 0 ≤ r) :
    Integrable (fun x => f x ^ r) s.μ := by
  let := s.finite
  exact Kahler.integrable_pow h hr

theorem raw_le_moment {p K : ℝ} (hp : 0 ≤ p) (hK : 0 ≤ K) :
    s.raw (2 * p) ≤ s.moment K p := by
  refine integral_mono (s.integrable_power s.contGradF (by positivity))
    (s.integrable_power (s.u_cont K) hp) ?_
  intro x
  change s.gradF x ^ ((2 : ℝ) * p) ≤ s.u K x ^ p
  rw [Real.rpow_mul (s.gradF_nonneg x), Real.rpow_two]
  apply Real.rpow_le_rpow (sq_nonneg _) _ hp
  exact le_mul_of_one_le_left (sq_nonneg _) (Real.one_le_exp (by positivity))

/-- Lower the exponent of the *gradient* from 2p to any positive q. -/
theorem lower_moment {q p : ℝ} (hq : 0 < q) (hqp : q ≤ 2 * p) :
    s.raw q ≤ s.μ.real univ + s.raw (2 * p) := by
  let := s.finite
  exact Kahler.moment_lower hq.le hqp s.contGradF s.gradF_nonneg

/-- From the actual trace estimate (4.7) to the shifted moment.
In particular this bound still contains the higher gradient moment. -/
theorem shifted_trace {A V r : ℝ} (hr : 0 < r) (hV : s.μ.real univ ≤ V) (hV0 : 0 ≤ V)
    (htr : (∫ x, s.tr x ^ r ∂s.μ) ≤ A * (s.raw (2 * r) + 1)) :
    s.traceMoment r ≤ (2 : ℝ) ^ r * (V + A) * (s.raw (2 * r) + 1) := by
  let := s.finite
  have hi := s.integrable_power s.contTr hr.le
  have hc : Integrable (fun _ : X => (1 : ℝ)) s.μ := integrable_const 1
  have h := integral_mono (s.integrable_power (continuous_const.add s.contTr) hr.le)
    ((hc.add hi).const_mul ((2 : ℝ) ^ r)) (f := fun x => (1 + s.tr x) ^ r)
  simp only [Pi.add_apply] at h
  rw [integral_const_mul, integral_add hc hi, integral_const, smul_eq_mul, mul_one] at h
  refine le_trans (h ?_) ?_
  · intro x
    change (1 + s.tr x) ^ r ≤ (2 : ℝ) ^ r * (1 + s.tr x ^ r)
    have hx := s.tr_nonneg x
    rcases le_total (s.tr x) 1 with h1 | h1
    · exact (Real.rpow_le_rpow (by positivity) (by linarith : 1 + s.tr x ≤ 2) hr.le).trans
        (le_mul_of_one_le_right (by positivity)
          (le_add_of_nonneg_right (Real.rpow_nonneg hx _)))
    · have h2 := Real.rpow_le_rpow (by positivity : 0 ≤ 1 + s.tr x)
        (by linarith : 1 + s.tr x ≤ 2 * s.tr x) hr.le
      rw [Real.mul_rpow (by norm_num) hx] at h2
      exact h2.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
        (by positivity))
  · rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [hV, htr, mul_nonneg hV0 (s.raw_nonneg (2 * r))]

end Slice

/-- A non-sharp Hölder constant for volume at most V. -/
def damping (p V : ℝ) : ℝ := ((2 * V)⁻¹) ^ p⁻¹ / 2

theorem damping_pos {p V : ℝ} (hV : 0 < V) : 0 < damping p V := by
  unfold damping
  positivity

/-- Moment comparison used in (4.211), proved by splitting at
R = (y / (2V))^(1/p) and integrating R u^p ≤ R^(p+1) + u^(p+1). -/
theorem Slice.higher_moment [CompactSpace X] [OpensMeasurableSpace X]
    (s : Slice X) (K : ℝ) {p V : ℝ} (hp : 0 < p) (hV : 0 < V)
    (hv : s.μ.real univ ≤ V) :
    damping p V * s.moment K p ^ (1 + p⁻¹) ≤ s.moment K (p + 1) := by
  let := s.finite
  let y := s.moment K p
  have hy : 0 ≤ y := s.moment_nonneg _ _
  let R := (y * (2 * V)⁻¹) ^ p⁻¹
  have hR : 0 ≤ R := Real.rpow_nonneg (by positivity) _
  have hRp : R ^ p = y * (2 * V)⁻¹ := Real.rpow_inv_rpow (by positivity) hp.ne'
  have h1 := s.integrable_power (s.u_cont K) hp.le
  have h2 := s.integrable_power (s.u_cont K) (show 0 ≤ p + 1 by positivity)
  have hc : Integrable (fun _ : X => R ^ (p + 1)) s.μ := integrable_const _
  have h := integral_mono (h1.const_mul R) (hc.add h2)
  simp only [Pi.add_apply] at h
  rw [integral_const_mul, integral_add hc h2, integral_const, smul_eq_mul] at h
  have hbound : R * y ≤ s.μ.real univ * R ^ (p + 1) + s.moment K (p + 1) := by
    apply h
    intro x
    change R * s.u K x ^ p ≤ R ^ (p + 1) + s.u K x ^ (p + 1)
    have hx := s.u_nonneg K x
    rw [Real.rpow_add_one' hR (by positivity), Real.rpow_add_one' hx (by positivity), mul_comm]
    rcases le_total (s.u K x) R with hxR | hxR
    · exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx hxR hp.le) hR).trans
        (le_add_of_nonneg_right (by positivity))
    · exact (mul_le_mul_of_nonneg_left hxR (by positivity)).trans
        (le_add_of_nonneg_left (by positivity))
  have hVeq : V * R ^ (p + 1) = R * y / 2 := by
    rw [Real.rpow_add_one' hR (by positivity), hRp]
    field_simp
  have hsmall := mul_le_mul_of_nonneg_right hv (Real.rpow_nonneg hR (p + 1))
  rw [hVeq] at hsmall
  change damping p V * y ^ (1 + p⁻¹) ≤ _
  have heq : damping p V * y ^ (1 + p⁻¹) = R * y / 2 := by
    unfold damping R
    rw [Real.rpow_one_add' hy (by positivity), Real.mul_rpow hy (by positivity)]
    ring
  rw [heq]
  linarith only [hbound, hsmall]

end PCF.ContinuationEstimates.SmallF
