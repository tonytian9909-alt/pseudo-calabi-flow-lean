module
public import LCMA.MixedStrictness
public import LCMA.QuotientGreen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A periodic cone with a codimension-two ridge

Take a complex one-dimensional quotient, in units where the radius-one
disk is inside the injectivity chart, and then take its product with
another compact factor. The profile is constant outside this disk.
Its radial derivative vanishes at radius one, so the source needs no
boundary measure. The product obstruction holds for any nonzero finite
measure on the second factor.
-/
@[expose] public section
noncomputable section
namespace LCMA.MixedStrictness
open MeasureTheory Metric Set SmallQuotientBall
open scoped ENNReal ContDiff

variable {Γ : AddSubgroup ℂ} [IsClosed (Γ : Set ℂ)]
  [MeasurableSpace (ℂ ⧸ Γ)] [BorelSpace (ℂ ⧸ Γ)] [CompactSpace (ℂ ⧸ Γ)]
  {μ : Measure (ℂ ⧸ Γ)} [μ.IsAddHaarMeasure]
local notation "q" => QuotientAddGroup.mk' Γ
local notation "B" => ball (0 : ℂ ⧸ Γ) 1

def cone (x : ℂ ⧸ Γ) := profile (min ‖x‖ 1)

def forcing (x : ℂ ⧸ Γ) := (B).indicator (fun z => ‖z‖⁻¹ - 2) x

omit [IsClosed (Γ : Set ℂ)] [MeasurableSpace (ℂ ⧸ Γ)] [BorelSpace (ℂ ⧸ Γ)]
  [CompactSpace (ℂ ⧸ Γ)] in
theorem cone_lipschitz (x y : ℂ ⧸ Γ) : |cone x - cone y| ≤ 2 * dist x y := by
  have hx : 0 ≤ min ‖x‖ 1 := by positivity
  have hy : 0 ≤ min ‖y‖ 1 := by positivity
  have h : |min ‖x‖ 1 - min ‖y‖ 1| ≤ |‖x‖ - ‖y‖| := by
    have h₁ := le_abs_self (‖x‖ - ‖y‖)
    have h₂ := neg_le_abs (‖x‖ - ‖y‖)
    rw [abs_le]
    rcases le_total ‖x‖ 1 with u | u <;> rcases le_total ‖y‖ 1 with v | v <;>
      simp only [min_eq_left u, min_eq_right u, min_eq_left v, min_eq_right v] <;>
      constructor <;> linarith
  unfold cone profile
  rw [show 2 * min ‖x‖ 1 - min ‖x‖ 1 ^ 2 - (2 * min ‖y‖ 1 - min ‖y‖ 1 ^ 2) =
    (2 - min ‖x‖ 1 - min ‖y‖ 1) * (min ‖x‖ 1 - min ‖y‖ 1) by ring, abs_mul,dist_eq_norm]
  exact mul_le_mul (abs_le.mpr ⟨by linarith [min_le_right ‖x‖ (1 : ℝ), min_le_right ‖y‖ (1 : ℝ)],
    by linarith⟩) (h.trans (abs_norm_sub_norm_le x y)) (abs_nonneg _) zero_le_two

omit [IsClosed (Γ : Set ℂ)] [MeasurableSpace (ℂ ⧸ Γ)] [BorelSpace (ℂ ⧸ Γ)]
  [CompactSpace (ℂ ⧸ Γ)] in
theorem forcing_mixed {n : ℕ} (hn : 2 ≤ n) (x : ℂ ⧸ Γ) :
    0 ≤ (n : ℝ) + forcing x ∧ |forcing x| ≤ n + ((n : ℝ) + forcing x) := by
  have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [abs_le]
  have low : -2 ≤ forcing x := by
    unfold forcing
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx]
      linarith [inv_nonneg.mpr (norm_nonneg x)]
    rw [indicator_of_notMem hx]
    norm_num
  constructor
  · linarith
  constructor <;> linarith

theorem forcing_integrable (chart : Chart Γ 1) :
    Integrable (forcing (Γ := Γ)) μ := by
  apply IntegrableOn.integrable_indicator _ measurableSet_ball
  rw [integrable_radial_iff Γ volume μ chart one_pos
    (f := fun r => r⁻¹ - 2) (by fun_prop)]
  exact source_integrable one_pos

theorem forcing_not_L2 (chart : Chart Γ 1) :
    ¬ MemLp (forcing (Γ := Γ)) 2 μ := by
  intro h
  have sq := (memLp_two_iff_integrable_sq h.aestronglyMeasurable).mp h
  have sq' : IntegrableOn (fun x : ℂ ⧸ Γ => (‖x‖⁻¹ - 2)^2) B μ := by
    refine sq.integrableOn.congr_fun ?_ measurableSet_ball
    intro x hx
    simp [forcing,hx]
  rw [integrable_radial_iff Γ volume μ chart one_pos
    (f := fun r => (r⁻¹ - 2)^2) (by fun_prop)] at sq'
  have h2 : MemLp source 2 (volume.restrict (ball 0 1)) :=
    (memLp_two_iff_integrable_sq (source_integrable one_pos).1).mpr sq'
  exact source_not_memLp one_pos (le_refl 2) (by simpa using h2)

theorem green_cone (chart : Chart Γ 1) {ξ : ℂ ⧸ Γ → ℝ}
    (ct : Continuous ξ) (sm : ContDiff ℝ 1 (ξ ∘ q)) :
    2 * (∫ x, forcing x * ξ x ∂μ) + dirichlet Γ volume μ 1 (deriv profile) ξ = 0 := by
  have eq : (fun x : ℂ ⧸ Γ => forcing x * ξ x) =
      (B).indicator (fun x => (‖x‖⁻¹ - 2) * ξ x) := by
    ext x
    by_cases hx : x ∈ B <;> simp [forcing,hx]
  rw [eq,integral_indicator measurableSet_ball]
  refine green Γ volume μ chart one_pos (f := fun r => r⁻¹ - 2)
    (by fun_prop) (source_integrable one_pos) ?_ ?_ ct sm
  · have cont : Continuous (deriv profile) := by
      rw [show deriv profile = fun r => 2*(1-r) from funext fun _ => (profile_deriv _).deriv]
      fun_prop
    exact (cont.comp continuous_norm).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : ℂ) 1) |>.mono_set ball_subset_closedBall
  intro v v' hv hi
  rw [Complex.finrank_real_complex]
  have aux := weak_ray hv hi
  refine Eq.trans ?_ ((congrArg (fun x : ℝ => 2*x) aux).trans (mul_zero _))
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro r _
  dsimp only
  norm_num
  ring

theorem forcing_centered (chart : Chart Γ 1) : (∫ x, forcing x ∂μ) = 0 := by
  have eq := green_cone (μ := μ) chart (ξ := fun _ => 1) continuous_const (by
    exact contDiff_const)
  simpa [dirichlet,Function.comp_def] using eq

variable {Y : Type*} [MeasurableSpace Y] {τ : Measure Y} [IsFiniteMeasure τ]

def productForcing (x : (ℂ ⧸ Γ) × Y) := forcing x.1

theorem product_integrable (chart : Chart Γ 1) :
    Integrable productForcing (μ.prod τ) := (forcing_integrable chart).comp_fst τ

theorem product_centered (chart : Chart Γ 1) :
    (∫ x, productForcing x ∂μ.prod τ) = 0 := by
  unfold productForcing
  rw [integral_fun_fst forcing,forcing_centered chart,smul_zero]

theorem product_not_memLp (chart : Chart Γ 1) (ht : τ ≠ 0) {n : ℕ} (hn : 2 ≤ n) :
    ¬ MemLp productForcing (n : ℝ≥0∞) (μ.prod τ) := by
  intro h
  have h2 : MemLp productForcing 2 (μ.prod τ) := h.mono_exponent (by exact_mod_cast hn)
  apply forcing_not_L2 (μ := μ) chart
  apply (memLp_two_iff_integrable_sq (forcing_integrable chart).aestronglyMeasurable).mpr
  apply (Integrable.comp_fst_iff ht).mp
  exact (memLp_two_iff_integrable_sq h2.aestronglyMeasurable).mp h2

/-- Even an arbitrary bounded term plus a power-integrable residual
cannot dominate the source. This excludes all smooth bounded traces. -/
theorem product_no_power_bound (chart : Chart Γ 1) (ht : τ ≠ 0) {n : ℕ} (hn : 2 ≤ n)
    (C : ℝ) {g : (ℂ ⧸ Γ) × Y → ℝ} (hg : MemLp g (n : ℝ≥0∞) (μ.prod τ)) :
    ¬ ∀ᵐ x ∂μ.prod τ, |productForcing x| ≤ C + |g x| := by
  intro h
  apply product_not_memLp (μ := μ) chart ht hn
  refine ((memLp_const (μ := μ.prod τ) C).add hg.abs).mono'
    (product_integrable chart).aestronglyMeasurable ?_
  simpa only [Real.norm_eq_abs, Pi.add_apply, Pi.abs_apply] using h

end LCMA.MixedStrictness
