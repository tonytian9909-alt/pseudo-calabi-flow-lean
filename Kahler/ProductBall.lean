module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Descending an exponential lift from the product unit ball

In Tian–Zheng, Claim 3.17, the inner cylinder has height one and the
outer cylinder has height two. Comparing the two without dividing by
the ball volume also covers measures with zero mass at the inner scale.
-/

@[expose] public section
namespace Kahler
open Set MeasureTheory

variable {X : Type*} {d W : X → ℝ}

def productUnitBall (d : X → ℝ) : Set (X × ℝ) :=
  {p | d p.1 ^ 2 + p.2 ^ 2 < 1}

theorem productUnitBall_subset (d : X → ℝ) :
    productUnitBall d ⊆ {x | d x < 1} ×ˢ Ioo (-1 : ℝ) 1 := by
  rintro ⟨x,t⟩ (h : d x ^ 2 + t ^ 2 < 1)
  change d x < 1 ∧ -1 < t ∧ t < 1
  constructor
  · nlinarith [sq_nonneg t, sq_nonneg (d x - 1)]
  constructor <;> nlinarith [sq_nonneg (d x), sq_nonneg (t - 1), sq_nonneg (t + 1)]

theorem product_ball_integrable [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    (a : ℝ) (iw : IntegrableOn W {x | d x < 1} μ) :
    IntegrableOn (fun p : X × ℝ => Real.exp (a*p.2) * W p.1)
      (productUnitBall d) (μ.prod volume) := by
  have cont : Continuous (fun t : ℝ => Real.exp (a*t)) :=
    (continuous_const.mul continuous_id).rexp
  have int : IntegrableOn (fun t : ℝ => Real.exp (a*t)) (Ioo (-1) 1) :=
    cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  apply IntegrableOn.mono_set _ (productUnitBall_subset d)
  rw [IntegrableOn, ← Measure.prod_restrict]
  simpa only [mul_comm] using Integrable.mul_prod iw int

theorem product_ball_mean [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {a C : ℝ} {y : X}
    (cd : Continuous d) (nn : ∀ x, 0 ≤ d x) (ha : 0 ≤ a) (hc : 0 ≤ C)
    (wn : ∀ x, 0 ≤ W x) (iw : IntegrableOn W {x | d x < 1} μ)
    (mean : (μ.prod volume).real (productUnitBall d) * W y ≤
      C * ∫ p in productUnitBall d, Real.exp (a*p.2) * W p.1 ∂μ.prod volume) :
    μ.real {x | d x < 1/2} * W y ≤
      2*C*Real.exp a * ∫ x in {x | d x < 1}, W x ∂μ := by
  let B := {x | d x < 1}
  let I := Ioo (-1 : ℝ) 1
  have small : {x | d x < 1/2} ×ˢ Ioo (-(1/2) : ℝ) (1/2) ⊆ productUnitBall d := by
    rintro ⟨x,t⟩ ⟨(hx : d x < 1/2), (ht : -(1/2) < t), (hs : t < 1/2)⟩
    change d x ^ 2 + t ^ 2 < 1
    nlinarith only [mul_pos (sub_pos.mpr hs) (sub_pos.mpr ht),
      pow_le_pow_left₀ (nn x) hx.le 2]
  have big : productUnitBall d ⊆ B ×ˢ I := productUnitBall_subset d
  have finite : (μ.prod volume) (productUnitBall d) < ⊤ := by
    refine (measure_mono big).trans_lt ?_
    rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top (measure_lt_top μ B) measure_Ioo_lt_top
  have vol := measureReal_mono small finite.ne
  rw [measureReal_prod_prod, Real.volume_real_Ioo] at vol
  norm_num at vol
  have meas : MeasurableSet (productUnitBall d) :=
    (isOpen_lt (((cd.comp continuous_fst).pow 2).add (continuous_snd.pow 2))
      continuous_const).measurableSet
  have int : IntegrableOn (fun p : X × ℝ => W p.1 * Real.exp a) (B ×ˢ I) (μ.prod volume) := by
    rw [IntegrableOn, ← Measure.prod_restrict]
    exact Integrable.mul_prod iw (integrableOn_const measure_Ioo_lt_top.ne)
  refine ((mul_le_mul_of_nonneg_right vol (wn y)).trans mean).trans ?_
  calc
    _ ≤ C * ∫ p in productUnitBall d, W p.1 * Real.exp a ∂μ.prod volume := by
      apply mul_le_mul_of_nonneg_left _ hc
      refine setIntegral_mono_on (product_ball_integrable a iw) (int.mono_set big) meas ?_
      intro p hp
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_of_le_one_right ha (big hp).2.2.le)) (wn p.1)
    _ ≤ C * ∫ p in B ×ˢ I, W p.1 * Real.exp a ∂μ.prod volume :=
      mul_le_mul_of_nonneg_left (setIntegral_mono_set int
        (.of_forall fun p => mul_nonneg (wn p.1) (Real.exp_pos _).le)
        (Filter.Eventually.of_forall fun _ => @big _)) hc
    _ = _ := by
      rw [setIntegral_prod_mul W (fun _ => Real.exp a), setIntegral_const, smul_eq_mul,
        show volume.real I = 2 by norm_num [I, Real.volume_real_Ioo]]
      unfold B
      ring

end Kahler
