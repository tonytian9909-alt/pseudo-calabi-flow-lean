module

public import Kahler.LocalBiholomorphism
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.Basic

/-! # A logarithmic pole for point extension

The section is written in a fixed holomorphic trivialization. Its fiber
norm uses the Euclidean metric even though the coordinate space itself
has the supremum norm. The scale can be chosen from a diameter bound
alone. Off the pole, the logarithmic denominator lies in `(0,1]`, so
removing the weight costs no additional factor.
-/

@[expose] public section
noncomputable section
namespace Kahler.LogPole
open MeasureTheory ComplexCoordinates
open scoped ContDiff

variable {ι : Type*} [Fintype ι] {c D : ℝ} {U : Set (ι → ℂ)} {q z : ι → ℂ}
local notation "W" => (ι → ℂ)

/-- Components of the section with prescribed simple zero. -/
def sectionMap (c : ℝ) (q z : W) : W := (c : ℂ) • (z - q)

def radius (c : ℝ) (q z : W) : ℝ :=
  ‖(WithLp.toLp 2 (sectionMap c q z) : EuclideanSpace ℂ ι)‖

def divisor (c : ℝ) (q z : W) : ℝ :=
  radius c q z ^ (2 * Fintype.card ι) * (-Real.log (radius c q z)) ^ 2

theorem smooth (c : ℝ) (q : W) : ContDiff ℂ ∞ (sectionMap c q) :=
  (contDiff_id.sub contDiff_const).const_smul (c : ℂ)

omit [Fintype ι] in
theorem eq_zero_iff (hc : 0 < c) : sectionMap c q z = 0 ↔ z = q := by
  simp [sectionMap, hc.ne', sub_eq_zero]

theorem radius_eq (hc : 0 < c) (q z : W) :
    radius c q z = c * dist (WithLp.toLp 2 z : EuclideanSpace ℂ ι) (WithLp.toLp 2 q) := by
  rw [radius, sectionMap, WithLp.toLp_smul, WithLp.toLp_sub, norm_smul,
    Complex.norm_real, Real.norm_of_nonneg hc.le, dist_eq_norm]

theorem radius_le (hc : 0 < c) (bound : c * D ≤ Real.exp (-1))
    (diam : ∀ x ∈ U, ∀ y ∈ U,
      dist (WithLp.toLp 2 x : EuclideanSpace ℂ ι) (WithLp.toLp 2 y) ≤ D)
    (hq : q ∈ U) (hz : z ∈ U) : radius c q z ≤ Real.exp (-1) := by
  rw [radius_eq hc]
  exact (mul_le_mul_of_nonneg_left (diam z hz q hq) hc.le).trans bound

theorem radius_le_one (diam : ∀ x ∈ U, ∀ y ∈ U,
    dist (WithLp.toLp 2 x : EuclideanSpace ℂ ι) (WithLp.toLp 2 y) ≤ 1)
    (hq : q ∈ U) (hz : z ∈ U) : radius (Real.exp (-1)) q z ≤ Real.exp (-1) :=
  radius_le (Real.exp_pos _) (mul_one _).le diam hq hz

omit [Fintype ι] in
theorem derivative (c : ℝ) (q z : W) :
    HasFDerivAt (sectionMap c q) ((c : ℂ) • ContinuousLinearMap.id ℂ W) z :=
  ((hasFDerivAt_id z).sub_const q).const_smul (c : ℂ)

theorem det_sq (hc : 0 < c) (q z : W) :
    ‖(fderiv ℂ (sectionMap c q) z).det‖ ^ 2 = c ^ (2 * Fintype.card ι) := by
  rw [(derivative c q z).fderiv]
  change ‖LinearMap.det ((c : ℂ) • (LinearMap.id : W →ₗ[ℂ] W))‖ ^ 2 = _
  rw [LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_pi, norm_pow,
    Complex.norm_real, Real.norm_of_nonneg hc.le, ← pow_mul, Nat.mul_comm]

theorem jac_det_sq [DecidableEq ι] (hc : 0 < c) (q z : W) :
    ‖(jac (sectionMap c q) z).det‖ ^ 2 = c ^ (2 * Fintype.card ι) := by
  rw [jac_det (derivative c q z).differentiableAt, det_sq hc]

/-- The logarithm diverges at the pole but is compensated by any
positive integral power of the radius. -/
theorem divisor_bounds {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 < r) (small : r ≤ Real.exp (-1)) :
    0 < r ^ (2 * n) * (-Real.log r) ^ 2 ∧ r ^ (2 * n) * (-Real.log r) ^ 2 ≤ 1 := by
  have lt := small.trans_lt (Real.exp_lt_one_iff.mpr (neg_neg_of_pos zero_lt_one))
  have log := neg_pos.mpr (Real.log_neg hr lt)
  have bound : r ^ n * -Real.log r ≤ 1 := by
    have cap : -Real.log r ≤ r⁻¹ := by
      rw [← Real.log_inv]
      exact Real.log_le_self (inv_nonneg.mpr hr.le)
    exact (mul_le_mul (pow_le_of_le_one hr.le lt.le hn.ne') cap log.le hr.le).trans_eq
      (mul_inv_cancel₀ hr.ne')
  rw [Nat.mul_comm 2 n, pow_mul, ← mul_pow]
  have pos := mul_pos (pow_pos hr n) log
  exact ⟨pow_pos pos _, pow_le_one₀ pos.le bound⟩

theorem integrable_le (ν : Measure W) [ν.IsAddHaarMeasure] (hn : 0 < Fintype.card ι)
    (op : IsOpen U) (hc : 0 < c) (small : ∀ z ∈ U, radius c q z ≤ Real.exp (-1))
    {F : W → ℝ} (reg : AEStronglyMeasurable F (ν.restrict U)) (pos : ∀ z ∈ U, 0 ≤ F z)
    (int : IntegrableOn (fun z => F z / divisor c q z) U ν) :
    IntegrableOn F U ν ∧ (∫ z in U, F z ∂ν) ≤ ∫ z in U, F z / divisor c q z ∂ν := by
  have : Nonempty ι := Fintype.card_pos_iff.mp hn
  have le : ∀ᵐ z ∂ν.restrict U, F z ≤ F z / divisor c q z := by
    filter_upwards [ae_restrict_mem op.measurableSet, (ν.restrict U).ae_ne q] with z hz ne
    have hr : 0 < radius c q z :=
      norm_pos_iff.mpr (fun h => ne ((eq_zero_iff hc).mp ((WithLp.toLp_eq_zero 2).mp h)))
    obtain ⟨hp,cap⟩ := divisor_bounds hn hr (small z hz)
    exact (div_one (F z)).symm.le.trans (div_le_div_of_nonneg_left (pos z hz) hp cap)
  have i : IntegrableOn F U ν := by
    apply Integrable.mono' int reg
    filter_upwards [ae_restrict_mem op.measurableSet, le] with z hz h
    rwa [Real.norm_of_nonneg (pos z hz)]
  exact ⟨i, integral_mono_ae i int le⟩

end Kahler.LogPole
