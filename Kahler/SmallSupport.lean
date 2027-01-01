module

public import Kahler.Sobolev.RelativeSpectralBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # From a small-support estimate to relative Faber–Krahn

Tian–Zheng (4.3)–(4.5). Given the lower volume growth exponent N,
choose the time so the lower bound for V on A is exactly μ(A)/c.
This produces the gain 1/N in the relative support volume.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MeasureTheory Set

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X]
  [Fintype κ] [MeasurableSpace X] [BorelSpace X] {a : ComplexCover ι κ X}

/-- An energy estimate for functions supported where the integral of
the reciprocal volume at time t is small. -/
def SmallSupport (u : a.Potential) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
    (μ : Measure X) (V : ℝ → X → ℝ) (T c C : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → t ≤ T → ∀ A : Set X, MeasurableSet A →
    IntegrableOn (fun x => (V t x)⁻¹) A μ →
    (∫ x in A, (V t x)⁻¹ ∂μ) ≤ c → ∀ z, a.Twice z → Function.support z ⊆ A →
      (∫ x, z x ^ 2 ∂μ) ≤ C * (t * ∫ x, (u.length z x) ^ 2 ∂u.probability ν)

variable {u : a.Potential} {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure]
  {μ : Measure X} {V : ℝ → X → ℝ} {T c C r d N : ℝ} {B : Set X}

/-- Only the volume growth bound on B at times up to r is needed. -/
theorem SmallSupport.faberKrahn (ss : u.SmallSupport ν μ V T c C)
    (hr : 0 < r) (hrt : r ≤ T) (hc : 0 < c) (hd : 0 < d) (hn : 0 < N)
    (hb : 0 < μ.real B)
    (volume : ∀ t : ℝ, 0 < t → t ≤ r → ∀ y ∈ B, d * (t/r)^N * μ.real B ≤ V t y)
    (measurable : ∀ t, 0 < t → t ≤ r → Measurable (V t)) :
    u.FaberKrahn ν μ B r (c*d) (C / (c*d)^(N⁻¹)) (N⁻¹) := by
  intro A sub meas small z hz supp
  have fin : μ A ≠ ⊤ := measure_ne_top_of_subset sub (ENNReal.toReal_pos_iff.mp hb).2.ne
  rcases (measureReal_nonneg (μ := μ) (s := A)).eq_or_lt with zero | ha
  · have off : ∀ x ∉ A, z x ^ 2 = 0 := by
      intro x hx
      rw [Function.notMem_support.mp (mt (@supp x) hx), zero_pow (by decide : 2 ≠ 0)]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero off,
      setIntegral_measure_zero _ ((measureReal_eq_zero_iff fin).mp zero.symm),
      ← zero, zero_div, Real.zero_rpow (inv_pos.mpr hn).ne', mul_zero, zero_mul]
  have cd := mul_pos hc hd
  have ratio := div_pos ha hb
  have base := div_pos ratio cd
  let t := (μ.real A / μ.real B / (c*d))^(N⁻¹) * r
  have ht : 0 < t := mul_pos (Real.rpow_pos_of_pos base _) hr
  have tr : t ≤ r := mul_le_of_le_one_left hr.le
    (Real.rpow_le_one base.le ((div_le_one cd).mpr small) (inv_pos.mpr hn).le)
  have scale : d * (t/r)^N * μ.real B = μ.real A / c := by
    unfold t
    rw [mul_div_cancel_right₀ _ hr.ne', Real.rpow_inv_rpow base.le hn.ne']
    field_simp
  have lower (y) (hy : y ∈ A) : μ.real A / c ≤ V t y :=
    scale.symm.le.trans (volume t ht tr y (sub hy))
  have bound (y) (hy : y ∈ A) : (V t y)⁻¹ ≤ (μ.real A / c)⁻¹ :=
    inv_anti₀ (div_pos ha hc) (lower y hy)
  have hi : IntegrableOn (fun x => (V t x)⁻¹) A μ := by
    refine IntegrableOn.of_bound (lt_top_iff_ne_top.mpr fin)
      (measurable t ht tr).inv.aestronglyMeasurable (μ.real A / c)⁻¹
      (ae_restrict_of_forall_mem meas ?_)
    intro y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr ((div_pos ha hc).le.trans (lower y hy)))]
    exact bound y hy
  have cost : (∫ x in A, (V t x)⁻¹ ∂μ) ≤ c := by
    refine (setIntegral_mono_on hi (integrableOn_const fin) meas bound).trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, inv_div, mul_div_cancel₀ _ ha.ne']
  refine (ss t ht (tr.trans hrt) A meas hi cost z hz supp).trans_eq ?_
  unfold t
  rw [Real.div_rpow ratio.le cd.le]
  ring

end Kahler.ComplexCover.Potential
