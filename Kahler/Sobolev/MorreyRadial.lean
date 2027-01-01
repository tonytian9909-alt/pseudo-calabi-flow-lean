module

public import Kahler.Sobolev.MorreyPath
public import Kahler.Sobolev.MorreyScale
public import Kahler.PowerIncrement
import Mathlib.Tactic.Ring

/-! # Comparing a point value with an integral on a nearby ball

The reference ball is fixed. Its centre and radius both move at speed
at most one. The Jacobian loss is integrable precisely in the range
used below, q greater than the real dimension.
-/
@[expose] public section
noncomputable section
namespace Kahler.Morrey
open Set Metric MeasureTheory

variable {W B : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W] [NormedAddCommGroup B] [NormedSpace ℝ B]
  [CompleteSpace B] (ν : Measure W) [ν.IsAddHaarMeasure]
  {K D U : Set W} {f : W → B} {x y v : W} {q A r δ α : ℝ}

def mass := ν.real (closedBall (0 : W) 1)

omit [BorelSpace W] in
theorem mass_pos : 0 < mass ν := by
  exact ENNReal.toReal_pos ((measure_ball_pos ν (0 : W) zero_lt_one).trans_le
    (measure_mono ball_subset_closedBall)).ne' measure_closedBall_lt_top.ne

def exponent (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] (q : ℝ) :=
  1 - (Module.finrank ℝ W : ℝ) / q

def ballIntegral (f : W → B) (y : W) (r : ℝ) :=
  ∫ z in closedBall (0:W) 1, f (y + r • z) ∂ν

omit [CompleteSpace B] in
theorem integral_bound (hd : IsCompact D) (hf : ContinuousOn f D) (hq : 1 ≤ q)
    (cap : (∫ z in D, ‖f z‖ ^ q ∂ν) ≤ A) (hr : 0 < r)
    (maps : MapsTo (fun z => x + r • z) (closedBall (0:W) 1) D) :
    ‖ballIntegral ν f x r‖ ≤ (mass ν + A) * r ^ (-(Module.finrank ℝ W : ℝ) / q) := by
  apply (norm_integral_le_integral_norm _).trans
  simpa only [zero_add, mass] using
    integral_scale ν hd hf.norm (fun _ _ => norm_nonneg _) hq cap hr
      (x := x) (v := 0) (by simpa only [zero_add] using maps)

theorem compare_integral (hd : IsCompact D) (ho : IsOpen U) (sub : D ⊆ U)
    (hf : ContDiffOn ℝ 1 f U) (hq : 1 ≤ q) (hg : 0 < exponent W q)
    (cap : (∫ z in D, ‖fderiv ℝ f z‖ ^ q ∂ν) ≤ A) (hr : 0 ≤ r) (hv : ‖v‖ ≤ 1)
    (maps : ∀ t ∈ Icc 0 r, MapsTo (fun z => x + t • (v + z)) (closedBall (0:W) 1) D) :
    ‖mass ν • f x - ballIntegral ν f (x + r • v) r‖ ≤
      2 * (mass ν + A) / exponent W q * r ^ exponent W q := by
  have df : ContinuousOn (fderiv ℝ f) D :=
    (show ContDiffOn ℝ 0 (fderiv ℝ f) U from hf.fderiv_of_isOpen ho (by simp)).continuousOn.mono sub
  have deriv := integral_path_deriv ν ho hf (fun t ht => (maps t ht).mono_right sub)
  have bound (t : ℝ) (ht : t ∈ Ioc 0 r) :
      ‖∫ z in closedBall (0:W) 1, fderiv ℝ f (x + t • (v + z)) (v + z) ∂ν‖ ≤
        2 * (mass ν + A) * t ^ (exponent W q - 1) := by
    have fit := maps t (Ioc_subset_Icc_self ht)
    have int : IntegrableOn (fun z => ‖fderiv ℝ f (x + t • (v + z))‖)
        (closedBall (0:W) 1) ν :=
      (df.norm.comp (continuous_const.add (continuous_const.smul
        (continuous_const.add continuous_id))).continuousOn fit).integrableOn_compact
        (isCompact_closedBall _ _)
    refine (norm_integral_le_of_norm_le (int.const_mul 2) ?_).trans ?_
    · filter_upwards [ae_restrict_mem measurableSet_closedBall] with z hz
      refine ((fderiv ℝ f _).le_opNorm (v+z)).trans ?_
      rw [mul_comm (2 : ℝ)]
      exact mul_le_mul_of_nonneg_left ((norm_add_le v z).trans
        ((add_le_add hv (mem_closedBall_zero_iff.mp hz)).trans_eq one_add_one_eq_two)) (norm_nonneg _)
    rw [integral_const_mul, mul_assoc, show exponent W q - 1 =
        -(Module.finrank ℝ W : ℝ) / q from by unfold exponent; ring]
    exact mul_le_mul_of_nonneg_left
      (integral_scale ν hd df.norm (fun _ _ => norm_nonneg _) hq cap ht.1 fit) zero_le_two
  have step := norm_sub_le_of_power_deriv hr hg
    (fun t ht => (deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht => deriv t (Ioc_subset_Icc_self ht)) bound
  simpa only [mass, ballIntegral, zero_smul, add_zero, setIntegral_const, smul_add, add_assoc]
    using step

end Kahler.Morrey
