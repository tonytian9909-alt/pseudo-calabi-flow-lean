module

public import Kahler.LogMassHessian
public import Kahler.LocalMAAffine
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Normalized logarithmic tests on polydiscs

The normalization uses an upper bound R on the squared Euclidean norm
of the displacement. The density estimate uses a separate bound Bε.
For the sup norm these bounds are 16m on the radius-four ball and
m t² on the radius-t ball. No comparison of t with four is needed.
-/
@[expose] public section
noncomputable section
namespace Kahler
open LocalMixed MixedGradient Metric Set
open scoped ComplexOrder ContDiff

variable {m : ℕ} {ε R B : ℝ}
local notation "W" => (Fin m → ℂ)

/-- Zero at the center, one where the coordinate square sum reaches R. -/
def normalizedLogMass (q : W) (ε R : ℝ) (x : W) :=
  (logMass q ε x - Real.log ε) / Real.log (1 + R/ε)

theorem normalizedLogMass_smooth (q : W) (he : 0 < ε) (R : ℝ) :
    ContDiff ℝ ∞ (normalizedLogMass q ε R) :=
  ((logMass_smooth q he).sub contDiff_const).div_const _

private theorem log_pos (he : 0 < ε) (hR : 0 < R) :
    0 < Real.log (1 + R/ε) :=
  Real.log_pos (lt_add_of_pos_right _ (div_pos hR he))

theorem normalizedLogMass_mem {q x : W} (he : 0 < ε) (hR : 0 < R)
    (hx : mass (x-q) ≤ R) : normalizedLogMass q ε R x ∈ Icc (0:ℝ) 1 := by
  have h := log_pos he hR
  have le : ε ≤ mass (x-q) + ε := le_add_of_nonneg_left (mass_nonneg _)
  refine ⟨div_nonneg (sub_nonneg.mpr (Real.log_le_log he le)) h.le,?_⟩
  rw [normalizedLogMass,logMass,div_le_one h,← Real.log_div (he.trans_le le).ne' he.ne',
    add_div,div_self he.ne',add_comm]
  exact Real.log_le_log (by have := mass_nonneg (x-q); positivity)
    (add_le_add_right (div_le_div_of_nonneg_right hx he.le) 1)

/-- The constant shift disappears and the Hessian gains exactly one
factor of the inverse normalizing logarithm. -/
theorem normalizedLogMass_form (q x : W) (he : 0 < ε) (R : ℝ) :
    form (normalizedLogMass q ε R) x =
      (Real.log (1 + R/ε))⁻¹ • form (logMass q ε) x := by
  have eq : normalizedLogMass q ε R = fun y => (Real.log (1 + R/ε))⁻¹ * logMass q ε y +
      -((Real.log (1 + R/ε))⁻¹ * Real.log ε) := by
    funext y
    rw [normalizedLogMass,div_eq_inv_mul,mul_sub,sub_eq_add_neg]
  rw [eq]
  exact form_const_mul_add ((logMass_smooth q he).of_le (by simp)).contDiffAt _ _

theorem normalizedLogMass_psh (q : W) (he : 0 < ε) (hR : 0 < R) (U : Set W) :
    ContinuousPSHOn U (normalizedLogMass q ε R) := by
  refine ContinuousPSHOn.mono (U := univ) ?_ (subset_univ _)
  rw [continuousPSHOn_iff_gram isOpen_univ
    ((normalizedLogMass_smooth q he R).of_le (by simp)).contDiffOn]
  intro x _
  change (form (normalizedLogMass q ε R) x).PosSemidef
  rw [normalizedLogMass_form q x he]
  exact (gram_logMass_pos q x he).posSemidef.smul (inv_pos.mpr (log_pos he hR)).le

/-- Exact density in the full exterior-power units of local capacity. -/
theorem normalizedLogMass_density (q x : W) (he : 0 < ε) (R : ℝ) :
    topWedgeDensity (form (normalizedLogMass q ε R) x) =
      (m.factorial:ℝ) * 2^m * ε /
        (Real.log (1 + R/ε)^m * (mass (x-q) + ε)^(m+1)) := by
  rw [normalizedLogMass_form q x he, topWedgeDensity_smul, form,
    topWedgeDensity_eq (gram_logMass_pos q x he).posSemidef,det_gram_logMass_re q x he,
    Fintype.card_fin,inv_pow,div_mul_eq_div_div,div_eq_mul_inv]
  ring

/-- The bound on the inner region is independent of how the outer
normalization R was chosen. -/
theorem normalizedLogMass_density_ge {q x : W} (he : 0 < ε) (hR : 0 < R)
    (hB : 0 ≤ B) (hx : mass (x-q) ≤ B * ε) :
    ((m.factorial:ℝ)*2^m / (B+1)^(m+1)) / (Real.log (1 + R/ε)^m * ε^m) ≤
      topWedgeDensity (form (normalizedLogMass q ε R) x) := by
  have h := log_pos he hR
  rw [normalizedLogMass_density q x he]
  calc
    _ = (m.factorial:ℝ)*2^m * ε /
        (Real.log (1 + R/ε)^m * ((B+1)*ε)^(m+1)) := by
      rw [mul_pow (B+1),pow_succ ε]
      field_simp
    _ ≤ _ := by
      have pos := add_pos_of_nonneg_of_pos (mass_nonneg (x-q)) he
      refine div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pos.le ?_ _) (by positivity))
      rw [add_mul,one_mul]
      exact add_le_add_left hx _

/-- One admissible test on any domain with the indicated quadratic bound.
The region of the density estimate is a separate closed polydisc. -/
theorem exists_logMassTest_on (hm : 0 < m) (q : W) {t : ℝ} (ht : 0 < t)
    {Ω : Set W} (size : ∀ x ∈ Ω, mass (x-q) ≤ (m:ℝ)*16) :
    ∃ f : W → ℝ, ContDiff ℝ ∞ f ∧ ContinuousPSHOn Ω f ∧
      (∀ x ∈ Ω, f x ∈ Icc (0:ℝ) 1) ∧ ∀ x ∈ closedBall q t,
        ((m.factorial:ℝ)*2^m / ((m:ℝ)+1)^(m+1)) /
          (Real.log (1 + (m:ℝ)*16/t^2)^m * t^(2*m)) ≤ topWedgeDensity (form f x) := by
  have he := sq_pos_of_pos ht
  have hR : 0 < (m:ℝ) * 16 := by positivity
  refine ⟨_,normalizedLogMass_smooth q he _,normalizedLogMass_psh q he hR _,
    fun x hx => normalizedLogMass_mem he hR (size x hx),?_⟩
  intro x hx
  rw [pow_mul]
  refine normalizedLogMass_density_ge he hR (Nat.cast_nonneg _) ((mass_le _).trans ?_)
  rw [Fintype.card_fin]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_iff_norm.mp hx) 2) (Nat.cast_nonneg _)

/-- For the sup norm the radius-four polydisc satisfies the outer bound. -/
theorem exists_logMassTest (hm : 0 < m) (q : W) {t : ℝ} (ht : 0 < t) :
    ∃ f : W → ℝ, ContDiff ℝ ∞ f ∧ ContinuousPSHOn (ball q 4) f ∧
      (∀ x ∈ ball q 4, f x ∈ Icc (0:ℝ) 1) ∧ ∀ x ∈ closedBall q t,
        ((m.factorial:ℝ)*2^m / ((m:ℝ)+1)^(m+1)) /
          (Real.log (1 + (m:ℝ)*16/t^2)^m * t^(2*m)) ≤ topWedgeDensity (form f x) := by
  refine exists_logMassTest_on hm q ht fun x hx => (mass_le _).trans ?_
  rw [Fintype.card_fin]
  exact mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (norm_nonneg _) (mem_ball_iff_norm.mp hx).le 2).trans_eq (by norm_num))
    (Nat.cast_nonneg _)

end Kahler
