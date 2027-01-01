module

public import Kahler.WeakVolumeLimit
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Concentration of weak limits of exponential penalties

On each open strict sublevel set the density is eventually uniformly
small. Portmanteau passes the zero mass to the limit. No rate relating
the convergence of the obstacles to growth of the exponent is needed.
-/
@[expose] public section
namespace Kahler
open Filter MeasureTheory Set
open scoped Topology NNReal ENNReal

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ m : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure m] {η : ℕ → Measure X}

/-- Vanishing mass on an open set passes to a weak limit of finite
measures. The masses need not be equal or positive. -/
theorem weak_limit_null_of_open [CompactSpace X] (hη : ∀ n, IsFiniteMeasure (η n))
    (weak : ∀ h : C(X,ℝ), Tendsto (fun n => ∫ x, h x ∂η n) atTop (𝓝 (∫ x, h x ∂m)))
    {U : Set X} (op : IsOpen U)
    (lim : Tendsto (fun n => (η n).real U) atTop (𝓝 0)) : m U = 0 := by
  let F (n : ℕ) : FiniteMeasure X := ⟨η n,hη n⟩
  let L : FiniteMeasure X := ⟨m,inferInstance⟩
  have h : Tendsto F atTop (𝓝 L) :=
    FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr fun g => weak ⟨g,g.continuous⟩
  by_contra hn
  have hp : 0 < m.real U := ENNReal.toReal_pos hn (measure_ne_top m U)
  let c : ℝ≥0 := ⟨m.real U / 2,(half_pos hp).le⟩
  have bound : ∀ᶠ n in atTop, F n U ≤ c := by
    filter_upwards [lim.eventually (gt_mem_nhds (half_pos hp))] with n hle
    exact NNReal.coe_le_coe.mp hle.le
  have hl := FiniteMeasure.apply_le_of_tendsto_of_isOpen h op bound
  exact (half_lt_self hp).not_ge (NNReal.coe_le_coe.mpr hl)

variable {g : ℕ → X → ℝ} {β : ℕ → ℝ}

omit [MetricSpace X] [BorelSpace X] in
/-- Local form of `Kahler.measureReal_exp_density_le`: the exponent
is bounded above only on the test set and need not be continuous. -/
theorem measureReal_exp_density_le_on {v : X → ℝ} {U : Set X} (meas : MeasurableSet U)
    {B : ℝ} (upper : ∀ x ∈ U, v x ≤ B) :
    (μ.withDensity (fun x => ENNReal.ofReal (Real.exp (v x)))).real U ≤
      Real.exp B * μ.real U := by
  have bd : (∫⁻ x in U, ENNReal.ofReal (Real.exp (v x)) ∂μ) ≤
      ENNReal.ofReal (Real.exp B) * μ U := by
    rw [← setLIntegral_const]
    exact setLIntegral_mono' meas fun x hx =>
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (upper x hx))
  rw [measureReal_def,withDensity_apply _ meas]
  apply (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
    bd).trans_eq
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.exp_pos _).le]
  rfl

variable [CompactSpace X] {w f : X → ℝ}

/-- If the penalties converge uniformly to w − f ≤ 0 and their
parameters diverge to +∞, only the contact set can carry limit mass. -/
theorem weak_support_of_penalty (hη : ∀ n, IsFiniteMeasure (η n))
    (hw : Continuous w) (hf : Continuous f) (hle : w ≤ f)
    (hg : TendstoUniformly g (w - f) atTop) (hβ : Tendsto β atTop atTop)
    (hdens : ∀ n, η n = μ.withDensity (fun x => ENNReal.ofReal (Real.exp (β n * g n x))))
    (weak : ∀ h : C(X,ℝ), Tendsto (fun n => ∫ x, h x ∂η n) atTop (𝓝 (∫ x, h x ∂m))) :
    m = m.restrict {x | w x = f x} := by
  have small (ε : ℝ) (he : 0 < ε) : ∀ᵐ x ∂m, -ε ≤ (w - f) x := by
    let U := {x | (w - f) x < -ε}
    have op : IsOpen U := isOpen_lt (hw.sub hf) continuous_const
    have lim : Tendsto (fun n => Real.exp (β n * -(ε/2)) * μ.real U) atTop (𝓝 0) := by
      have exp := Real.tendsto_exp_atBot.comp
        (hβ.atTop_mul_const_of_neg (neg_neg_of_pos (half_pos he)))
      simpa only [Function.comp_def,zero_mul] using exp.mul_const (μ.real U)
    have cap : ∀ᶠ n in atTop, (η n).real U ≤ Real.exp (β n * -(ε/2)) * μ.real U := by
      filter_upwards [Metric.tendstoUniformly_iff.mp hg _ (half_pos he),
        hβ.eventually (eventually_ge_atTop 0)] with n near hn
      rw [hdens]
      apply measureReal_exp_density_le_on op.measurableSet
      intro x hx
      apply mul_le_mul_of_nonneg_left _ hn
      have q := (abs_lt.mp ((Real.dist_eq _ _).symm.trans_lt (near x))).1
      linarith only [q, show (w-f) x < -ε from hx]
    have null := weak_limit_null_of_open hη weak op
      (squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) cap lim)
    simpa only [ae_iff,not_le] using null
  let ε (n : ℕ) := 1 / ((n : ℝ) + 1)
  have lim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  symm
  apply Measure.restrict_eq_self_of_ae_mem
  filter_upwards [ae_all_iff.mpr (fun n => small (ε n) (by unfold ε; positivity))] with x hx
  have h : 0 ≤ (w-f) x := by simpa only [neg_zero] using le_of_tendsto' lim.neg hx
  exact (hle x).antisymm (sub_nonneg.mp h)

end Kahler
