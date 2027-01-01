module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Separation of the mixed and power bounds on a transverse disk

Tian–Zheng §5.3.5.  Work in the first complex coordinate.  Subtracting
a quadratic from the cone makes the normal derivative at radius one
zero. Thus the extension by the boundary value has no boundary charge.
The factor two corresponds to the convention Δ = (1/2) Δ_real.

The integrability obstruction uses planar Lebesgue measure. The weak
identity is stated on each ray with the polar Jacobian, including the
inner endpoint. No differentiability at the vertex is presumed.
-/
@[expose] public section
noncomputable section
namespace LCMA.MixedStrictness
open MeasureTheory Metric Set Real
open scoped ENNReal

/-- The full local threshold at the codimension-two singularity. -/
theorem inverse_power_iff {R p : ℝ} (hR : 0 < R) :
    IntegrableOn (fun z : ℂ => ‖z‖⁻¹ ^ p) (ball 0 R) volume ↔ p < 2 := by
  rw [integrableOn_fun_norm_addHaar volume (f := fun r => r⁻¹ ^ p),
    Complex.finrank_real_complex]
  have eq : EqOn (fun y : ℝ => y ^ (2 - 1 : ℕ) • (y⁻¹ ^ p))
      (fun y => y ^ (1 - p)) (Ioo 0 R) := by
    intro y hy
    simp only [Nat.reduceSub, pow_one, smul_eq_mul]
    rw [Real.inv_rpow hy.1.le, Real.rpow_sub hy.1, Real.rpow_one, div_eq_mul_inv]
  rw [integrableOn_congr_fun eq measurableSet_Ioo, intervalIntegral.integrableOn_Ioo_rpow_iff hR]
  constructor <;> intro h <;> linarith

def profile (r : ℝ) : ℝ := 2*r - r^2

def source (z : ℂ) : ℝ := ‖z‖⁻¹ - 2

theorem profile_deriv (r : ℝ) : HasDerivAt profile (2 * (1 - r)) r := by
  convert ((hasDerivAt_id' r).const_mul 2).sub ((hasDerivAt_id' r).pow 2) using 1
  · ext x
    simp [profile, mul_comm]
  · norm_num
    ring

/-- On the closed disk, with no exception at zero. -/
theorem lipschitz {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    |profile ‖z‖ - profile ‖w‖| ≤ 2 * ‖z - w‖ := by
  rw [show profile ‖z‖ - profile ‖w‖ = (2 - ‖z‖ - ‖w‖) * (‖z‖ - ‖w‖) by
    unfold profile; ring, abs_mul]
  exact mul_le_mul (abs_le.mpr ⟨by linarith, by linarith [norm_nonneg z, norm_nonneg w]⟩)
    (abs_norm_sub_norm_le z w) (abs_nonneg _) (by norm_num)

/-- The radial weak equation for a test restricted to any ray.
Both endpoint fluxes vanish, even for a test nonzero at the center. -/
theorem weak_ray {v v' : ℝ → ℝ}
    (hv : ∀ r ∈ Icc (0 : ℝ) 1, HasDerivAt v (v' r) r)
    (hi : IntervalIntegrable v' volume 0 1) :
    (∫ r in (0 : ℝ)..1, r * ((r⁻¹ - 2) * v r + (1 / 2) * deriv profile r * v' r)) = 0 := by
  have d : ∀ r ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun x => x * (1 - x)) (1 - 2 * r) r := by
    intro r _
    convert (hasDerivAt_id' r).mul ((hasDerivAt_id' r).const_sub 1) using 1
    ring
  have eq := intervalIntegral.integral_deriv_mul_eq_sub d
    (by simpa [uIcc_of_le zero_le_one] using hv : ∀ r ∈ uIcc (0 : ℝ) 1, HasDerivAt v (v' r) r)
    ((by fun_prop : Continuous (fun r : ℝ => 1 - 2*r)).intervalIntegrable 0 1) hi
  simp only [sub_self, mul_zero, zero_mul] at eq
  refine Eq.trans ?_ eq
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r hr
  dsimp only
  rw [(profile_deriv r).deriv]
  have : r ≠ 0 := hr.1.ne'
  field_simp

theorem zero_mass : (∫ r in (0 : ℝ)..1, r * (r⁻¹ - 2)) = 0 := by
  simpa using weak_ray (v := fun _ => 1) (v' := fun _ => 0)
    (fun r _ => hasDerivAt_const r 1) intervalIntegrable_const

theorem source_integrable {R : ℝ} (hR : 0 < R) :
    IntegrableOn source (ball 0 R) volume := by
  have hi : IntegrableOn (fun z : ℂ => ‖z‖⁻¹) (ball 0 R) volume := by
    simpa using (inverse_power_iff (p := 1) hR).mpr (by norm_num)
  exact hi.sub (integrableOn_const measure_ball_lt_top.ne)

theorem source_not_memLp {R : ℝ} (hR : 0 < R) {n : ℕ} (hn : 2 ≤ n) :
    ¬ MemLp source (n : ℝ≥0∞) (volume.restrict (ball 0 R)) := by
  let μ := (volume : Measure ℂ).restrict (ball 0 R)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  intro hs
  have h2 : MemLp source 2 μ := hs.mono_exponent (by exact_mod_cast hn)
  have hi : MemLp (fun z : ℂ => ‖z‖⁻¹) 2 μ := by
    convert h2.add (memLp_const (μ := μ) (2 : ℝ)) using 1
    ext z
    simp [source]
  have bad := (memLp_two_iff_integrable_sq hi.aestronglyMeasurable).mp hi
  apply (lt_irrefl (2 : ℝ)) ∘ (inverse_power_iff (p := 2) hR).mp
  simpa only [Real.rpow_two, IntegrableOn, μ] using bad

/-- This is the decomposition with a = n, B = 1 and K = 0. -/
theorem mixed_bound {n : ℕ} (hn : 2 ≤ n) (z : ℂ) :
    0 ≤ (n : ℝ) + source z ∧ |source z| ≤ n + ((n : ℝ) + source z) := by
  have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h' : 0 ≤ ‖z‖⁻¹ := by positivity
  unfold source
  rw [abs_le]
  constructor
  · linarith
  constructor <;> linarith

/-- A bounded trace term is harmless for the Lⁿ obstruction, even
when the residual in a hypothetical decomposition is signed. -/
theorem no_power_bound {R : ℝ} (hR : 0 < R) {n : ℕ} (hn : 2 ≤ n)
    (C : ℝ) {g : ℂ → ℝ} (hg : MemLp g (n : ℝ≥0∞) (volume.restrict (ball 0 R))) :
    ¬ ∀ᵐ z ∂volume.restrict (ball 0 R), |source z| ≤ C + |g z| := by
  let μ := (volume : Measure ℂ).restrict (ball 0 R)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  intro h
  apply source_not_memLp hR hn
  refine ((memLp_const (μ := μ) C).add hg.abs).mono' (source_integrable hR).1 ?_
  simpa only [Real.norm_eq_abs, Pi.add_apply, Pi.abs_apply] using h

end LCMA.MixedStrictness
