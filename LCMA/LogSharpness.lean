module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Endpoint and optimal exponent in the logarithmic estimate

Tian–Zheng, Proposition 5.24. The real variable s is log(1/r).
All integrals below use the original profile, including its extra
logarithm. The lower bound is obtained on the single interval [s, 2s].
-/
@[expose] public section
noncomputable section
namespace LCMA.LogSharpness
open Real MeasureTheory Filter Set Topology Metric

variable {s δ γ m : ℝ} {n : ℕ}

def slope (δ s : ℝ) : ℝ := s ^ (-1 - δ) / log s

def primitive (δ s : ℝ) : ℝ := ∫ t in exp 1..s, slope δ t

def value (δ : ℝ) : ℝ := ∫ t in Ioi (exp 1), slope δ t

def profile (δ r : ℝ) : ℝ := primitive δ (-log r)

private theorem one_lt_e : 1 < exp 1 := one_lt_exp_iff.mpr one_pos

private theorem log_ge (hs : exp 1 ≤ s) : 1 ≤ log s := by
  simpa using log_le_log (exp_pos _) hs

theorem slope_pos (δ : ℝ) (hs : exp 1 ≤ s) : 0 < slope δ s :=
  div_pos (rpow_pos_of_pos ((exp_pos _).trans_le hs) _) (zero_lt_one.trans_le (log_ge hs))

theorem slope_le (δ : ℝ) (hs : exp 1 ≤ s) : slope δ s ≤ s ^ (-1 - δ) :=
  div_le_self (rpow_nonneg ((exp_pos _).le.trans hs) _) (log_ge hs)

theorem slope_le_one (hd : 0 ≤ δ) (hs : exp 1 ≤ s) : slope δ s ≤ 1 :=
  (slope_le δ hs).trans (rpow_le_one_of_one_le_of_nonpos (one_lt_e.le.trans hs) (by linarith))

theorem slope_deriv (δ : ℝ) (hs : exp 1 ≤ s) :
    HasDerivAt (slope δ) (-((1 + δ) + (log s)⁻¹) * slope δ s / s) s := by
  have hp := ((exp_pos _).trans_le hs).ne'
  have hl := (zero_lt_one.trans_le (log_ge hs)).ne'
  have d := ((hasDerivAt_id' s).rpow_const (p := -1 - δ) (Or.inl hp)).div
    (hasDerivAt_log hp) hl
  convert d using 1
  · rfl
  unfold slope
  rw [rpow_sub_one hp]
  field_simp
  ring

theorem primitive_deriv (δ : ℝ) (hs : exp 1 ≤ s) :
    HasDerivAt (primitive δ) (slope δ s) s := by
  apply intervalIntegral.integral_hasDerivAt_right _ _ (slope_deriv δ hs).continuousAt
  · exact ContinuousOn.intervalIntegrable_of_Icc hs fun t ht =>
      (slope_deriv δ ht.1).continuousAt.continuousWithinAt
  · exact (by unfold slope; fun_prop : Measurable (slope δ)).stronglyMeasurable.stronglyMeasurableAtFilter

/-- In the critical case the primitive diverges exactly as log log s. -/
theorem endpoint_eq (hs : exp 1 ≤ s) : primitive 0 s = log (log s) := by
  have d : ∀ t ∈ uIcc (exp 1) s, HasDerivAt (fun x => log (log x)) (slope 0 t) t := by
    rw [uIcc_of_le hs]
    intro t ht
    simpa [slope, rpow_neg_one] using
      (hasDerivAt_log ((exp_pos _).trans_le ht.1).ne').log
        (zero_lt_one.trans_le (log_ge ht.1)).ne'
  have hi := ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hs
    (fun t ht => (slope_deriv 0 ht.1).continuousAt.continuousWithinAt)
  simpa [primitive] using intervalIntegral.integral_eq_sub_of_hasDerivAt d hi

theorem endpoint_diverges : Tendsto (profile 0) (𝓝[>] 0) atTop := by
  have lim := (tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero)
  refine (tendsto_log_atTop.comp (tendsto_log_atTop.comp lim)).congr' ?_
  filter_upwards [lim.eventually (eventually_ge_atTop (exp 1))] with r hr
  exact (endpoint_eq hr).symm

/-- The change of variables y = log s reduces the critical integral to y⁻ⁿ. -/
theorem weighted_integrable (hn : 2 ≤ n) (cancel : m - n * (1 + δ) = -1) :
    IntegrableOn (fun s => s ^ m * slope δ s ^ n) (Ioi (exp 1)) volume := by
  have hi : IntegrableOn (fun t : ℝ => t ^ (-(n : ℝ))) (log '' Ioi (exp 1)) volume := by
    rw [image_log_Ioi (exp_pos _), log_exp]
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    exact integrableOn_Ioi_rpow_of_lt (by linarith) one_pos
  have sub : Ioi (exp 1) ⊆ Ioi 0 := Ioi_subset_Ioi (exp_pos _).le
  have change := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun t ht => (hasDerivAt_log (ne_of_gt (sub ht))).hasDerivWithinAt)
    (log_injOn_pos.mono sub) _).mp hi
  refine change.congr_fun ?_ measurableSet_Ioi
  intro t ht
  have hp : 0 < t := sub ht
  have hl : 0 ≤ log t := zero_le_one.trans (log_ge (le_of_lt ht))
  dsimp only [slope, smul_eq_mul]
  rw [abs_of_pos (inv_pos.mpr hp), rpow_neg hl, rpow_natCast, div_pow, ← rpow_mul_natCast hp.le,
    ← mul_div_assoc, ← rpow_add hp, show m + (-1 - δ) * n = -1 by linarith,
    rpow_neg_one, div_eq_mul_inv]

theorem slope_integrable (hd : 0 < δ) :
    IntegrableOn (slope δ) (Ioi (exp 1)) volume := by
  have h := integrableOn_Ioi_rpow_of_lt (a := -1 - δ) (by linarith) (exp_pos 1)
  refine Integrable.mono' h (by unfold slope; fun_prop : Measurable (slope δ)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs, abs_of_pos (slope_pos δ (le_of_lt ht))]
  exact slope_le δ (le_of_lt ht)

theorem profile_limit (hd : 0 < δ) : Tendsto (profile δ) (𝓝[>] 0) (𝓝 (value δ)) :=
  intervalIntegral_tendsto_integral_Ioi _ (slope_integrable hd) (tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero)

theorem tail_lower (hd : 0 < δ) (hs : exp 1 ≤ s) :
    (2 : ℝ) ^ (-1 - δ) / 2 * (s ^ (-δ) / log s) ≤ value δ - primitive δ s := by
  have hp := (exp_pos 1).trans_le hs
  have hl := zero_lt_one.trans_le (log_ge hs)
  have hi := slope_integrable hd
  have eq : value δ - primitive δ s = ∫ t in Ioi s, slope δ t := by
    unfold value primitive
    rw [← intervalIntegral.integral_Ioi_sub_Ioi hi hs, sub_sub_cancel]
  rw [eq]
  have ht : IntegrableOn (slope δ) (Ioi s) volume := hi.mono_set (Ioi_subset_Ioi hs)
  have sub : Ioc s (2*s) ⊆ Ioi s := Ioc_subset_Ioi_self
  have h₁ := setIntegral_mono_set ht (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t h
    exact (slope_pos δ (hs.trans (le_of_lt h))).le) (Eventually.of_forall sub)
  refine le_trans ?_ h₁
  have low : ∀ t ∈ Ioc s (2*s), (2*s) ^ (-1 - δ) / (2 * log s) ≤ slope δ t := by
    intro t h
    have hlog : log t ≤ 2 * log s := by
      refine (log_le_log (hp.trans h.1) h.2).trans ?_
      rw [log_mul (by norm_num) hp.ne']
      linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num), log_ge hs]
    exact div_le_div₀ (rpow_nonneg (hp.trans h.1).le _)
      (rpow_le_rpow_of_nonpos (hp.trans h.1) h.2 (by linarith)) (hl.trans_le (log_le_log hp h.1.le)) hlog
  refine le_trans ?_ (setIntegral_ge_of_const_le measurableSet_Ioc
    (measure_Ioc_lt_top.ne) low (ht.mono_set sub))
  rw [volume_real_Ioc, max_eq_left (by linarith), smul_eq_mul, mul_rpow (by norm_num) hp.le,
    show -1 - δ = -δ - 1 by ring, rpow_sub_one hp.ne']
  field_simp
  exact le_of_eq (by ring)

/-- A logarithmic loss cannot absorb a fixed positive power. -/
theorem power_div_log (hd : 0 < δ) :
    Tendsto (fun s : ℝ => s ^ δ / log s) atTop atTop := by
  have h : Tendsto (fun s : ℝ => log s / s ^ δ) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(isLittleO_log_rpow_atTop hd).tendsto_div_nhds_zero, ?_⟩
    filter_upwards [eventually_gt_atTop 1] with s hs
    exact div_pos (log_pos hs) (rpow_pos_of_pos (zero_lt_one.trans hs) _)
  simpa only [Function.comp_def, inv_div] using tendsto_inv_nhdsGT_zero.comp h

theorem exponent_sharp (hd : 0 < δ) (hg : δ < γ) :
    Tendsto (fun r => log (exp 1 / r) ^ γ * |value δ - profile δ r|) (𝓝[>] 0) atTop := by
  have lim := (power_div_log (sub_pos.mpr hg)).comp
    (tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero)
  have hc : 0 < (2 : ℝ) ^ (-1 - δ) / 2 := by positivity
  refine tendsto_atTop_mono' _ ?_ (lim.const_mul_atTop hc)
  filter_upwards [self_mem_nhdsWithin, (tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero).eventually
    (eventually_ge_atTop (exp 1))] with r hr hs
  change exp 1 ≤ -log r at hs
  have hp := (exp_pos 1).trans_le hs
  have ht : (-log r) ^ γ ≤ log (exp 1 / r) ^ γ := by
    rw [log_div (exp_pos _).ne' (ne_of_gt hr), log_exp]
    exact rpow_le_rpow hp.le (by linarith) (hd.trans hg).le
  refine le_trans ?_ (mul_le_mul ht ((tail_lower hd hs).trans (le_abs_self _))
    (mul_nonneg hc.le (div_nonneg (rpow_nonneg hp.le _) (zero_le_one.trans (log_ge hs))))
      (le_trans (rpow_nonneg hp.le _) ht))
  dsimp only [Function.comp_def]
  rw [sub_eq_add_neg γ δ, rpow_add hp]
  exact le_of_eq (by ring)

/-- The unboundedness survives changes on null sets and subtraction of
any constant. The measure need not be Lebesgue in these coordinates. -/
theorem endpoint_not_ae_bounded {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {μ : Measure X} [μ.IsOpenPosMeasure] [NullSingletonClass μ]
    (x : X) {R : ℝ} (hR : 0 < R) (c B : ℝ) :
    ¬ ∀ᵐ y ∂μ.restrict (ball x R), |profile 0 (dist y x) - c| ≤ B := by
  intro h
  obtain ⟨ε,hε,large⟩ := Metric.mem_nhdsWithin_iff.mp
    (endpoint_diverges.eventually (eventually_gt_atTop (B+c)))
  have hμ := measure_ball_pos μ x (lt_min hε hR)
  have hv : ∀ᵐ y ∂μ, y ∉ ball x (min ε R) := by
    filter_upwards [(ae_restrict_iff' measurableSet_ball).mp h,
      μ.ae_ne x] with y hy hyx
    intro hball
    have dd := lt_min_iff.mp (mem_ball.mp hball)
    have hl : B + c < profile 0 (dist y x) := large
      ⟨by simpa [mem_ball,Real.dist_eq] using dd.1, dist_pos.mpr hyx⟩
    linarith [(abs_le.mp (hy (mem_ball.mpr dd.2))).2]
  exact hμ.ne' (by simpa only [ae_iff,not_not,ofPred_mem_eq] using hv)

/-- The explicitly differentiated radial Laplacian, including the
normalization factor 1/2 in (1.1c). -/
def source (n : ℕ) (δ r : ℝ) : ℝ :=
  let s := -log r
  (deriv (slope δ) s - (2*(n : ℝ)-2) * slope δ s) / (2*r^2)

theorem profile_deriv (δ : ℝ) {r : ℝ} (hr : 0 < r) (hs : exp 1 ≤ -log r) :
    HasDerivAt (profile δ) (-slope δ (-log r) / r) r := by
  convert (primitive_deriv δ hs).comp r (hasDerivAt_log hr.ne').neg using 1
  · rfl
  · simp [div_eq_mul_inv]

theorem velocity_deriv (δ : ℝ) {r : ℝ} (hr : 0 < r) (hs : exp 1 ≤ -log r) :
    HasDerivAt (fun x => -slope δ (-log x) / x)
      ((deriv (slope δ) (-log r) + slope δ (-log r)) / r^2) r := by
  have hslope := slope_deriv δ hs
  rw [hslope.deriv]
  convert (hslope.comp r (hasDerivAt_log hr.ne').neg).neg.div (hasDerivAt_id' r) hr.ne' using 1
  · rfl
  · dsimp only [Function.comp_def, Pi.neg_apply]
    field_simp
    ring

theorem radial_equation (n : ℕ) (δ : ℝ) {r : ℝ} (hr : 0 < r) (hs : exp 1 ≤ -log r) :
    deriv (fun x => -slope δ (-log x) / x) r +
      (2*(n : ℝ) - 1) / r * deriv (profile δ) r = 2 * source n δ r := by
  rw [(profile_deriv δ hr hs).deriv, (velocity_deriv δ hr hs).deriv]
  unfold source
  field_simp
  ring
/-- An explicit coefficient, fixed before choosing the radius. -/
def coefficient (n : ℕ) (δ : ℝ) := 2 + δ + 2*(n : ℝ)

theorem coefficient_pos (n : ℕ) (hd : 0 ≤ δ) : 0 < coefficient n δ := by
  unfold coefficient
  positivity

theorem source_bound (hn : 2 ≤ n) (hd : 0 ≤ δ) (hs : exp 1 ≤ s) {r : ℝ}
    (he : -log r = s) (hr : 0 < r) :
    |source n δ r| ≤ coefficient n δ * slope δ s / r^2 := by
  have hp := (exp_pos 1).trans_le hs
  have ha := slope_pos δ hs
  have h₁ := one_lt_e.le.trans hs
  have h₂ : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h₃ := inv_le_one_of_one_le₀ (log_ge hs)
  have h₄ := inv_nonneg.mpr (zero_le_one.trans (log_ge hs))
  have h₅ : 0 ≤ (1 + δ + (log s)⁻¹) * slope δ s := by positivity
  have h₆ : (1 + δ + (log s)⁻¹) * slope δ s / s ≤ (2 + δ) * slope δ s :=
    (div_le_self h₅ h₁).trans (mul_le_mul_of_nonneg_right (by linarith) ha.le)
  have h₇ : 0 ≤ (2*(n : ℝ)-2) * slope δ s := mul_nonneg (by linarith) ha.le
  dsimp only [source, coefficient]
  rw [he, (slope_deriv δ hs).deriv, neg_mul, neg_div, abs_div, abs_of_pos (by positivity : 0 < 2*r^2),
    abs_of_nonpos (by linarith [div_nonneg h₅ hp.le])]
  rw [← div_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  nlinarith [mul_nonneg hd ha.le, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) ha.le]

/-- The Orlicz weight costs at most a fixed multiple of s. -/
theorem log_source_bound (hn : 2 ≤ n) (hd : 0 ≤ δ) (hs : exp 1 ≤ s) :
    log (exp 1 + |source n δ (exp (-s))|) ≤ (coefficient n δ + 2) * s := by
  have hp := (exp_pos 1).trans_le hs
  have hc := coefficient_pos n hd
  have h₁ := one_lt_e.le.trans hs
  have bound := source_bound hn hd hs (by simp : -log (exp (-s)) = s) (exp_pos _)
  have up : |source n δ (exp (-s))| ≤ coefficient n δ * exp (2*s) := by
    refine bound.trans ?_
    rw [exp_neg, inv_pow, div_inv_eq_mul, two_mul, exp_add, ← sq]
    gcongr
    exact mul_le_of_le_one_right hc.le (slope_le_one hd hs)
  have cap : exp 1 + |source n δ (exp (-s))| ≤ (1 + coefficient n δ) * exp (2*s) := by
    rw [add_mul, one_mul]
    exact add_le_add (exp_le_exp.mpr (by linarith)) up
  refine (log_le_log (by positivity) cap).trans ?_
  rw [log_mul (by positivity) (exp_pos _).ne', log_exp]
  nlinarith [log_le_sub_one_of_pos (by positivity : 0 < 1 + coefficient n δ)]

def moment (n : ℕ) (δ m r : ℝ) :=
  |source n δ r| ^ n * log (exp 1 + |source n δ r|) ^ m

/-- The polar Jacobian, including dr under the change r = exp(-s),
cancels the entire singular power of the radius. -/
theorem polar_bound (hn : 2 ≤ n) (hd : 0 ≤ δ) (hm : 0 ≤ m) (hs : exp 1 ≤ s) :
    exp (-s) * (exp (-s) ^ (2*n - 1) * moment n δ m (exp (-s))) ≤
      (coefficient n δ ^ n * (coefficient n δ + 2) ^ m) * (s ^ m * slope δ s ^ n) := by
  have hp := (exp_pos 1).trans_le hs
  have hc := coefficient_pos n hd
  have ha := slope_pos δ hs
  have bound := source_bound hn hd hs (by simp : -log (exp (-s)) = s) (exp_pos _)
  have hl := log_source_bound hn hd hs
  have hlog : 0 ≤ log (exp 1 + |source n δ (exp (-s))|) :=
    log_nonneg (one_lt_e.le.trans (le_add_of_nonneg_right (abs_nonneg _)))
  unfold moment
  rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ 2*n), pow_mul]
  calc
    _ ≤ ((exp (-s))^2)^n * ((coefficient n δ * slope δ s / (exp (-s))^2)^n *
        ((coefficient n δ + 2) * s) ^ m) := by gcongr
    _ = _ := by
      rw [div_pow, mul_pow, mul_rpow (by positivity) hp.le]
      field_simp
theorem measurable_source (n : ℕ) (δ : ℝ) : Measurable (source n δ) := by
  have hd := measurable_deriv (slope δ)
  unfold source slope at *
  fun_prop

theorem moment_integrable_radial (hn : 2 ≤ n) (hd : 0 ≤ δ) (hm : 0 ≤ m)
    (cancel : m - n * (1 + δ) = -1) :
    IntegrableOn (fun r => r ^ (2*n-1) * moment n δ m r)
      (Ioo 0 (exp (-exp 1))) volume := by
  let φ := fun s : ℝ => exp (-s)
  have im : φ '' Ioi (exp 1) = Ioo 0 (exp (-exp 1)) := by
    ext r
    constructor
    · rintro ⟨s,hs,rfl⟩
      exact ⟨exp_pos _,exp_lt_exp.mpr (neg_lt_neg hs)⟩
    · intro hr
      refine ⟨-log r, ?_, by simp [φ,exp_log hr.1]⟩
      exact lt_neg.mpr (by rw [← exp_lt_exp, exp_log hr.1]; exact hr.2)
  have der : ∀ s ∈ Ioi (exp 1), HasDerivWithinAt φ (-exp (-s)) (Ioi (exp 1)) s := by
    intro s _
    simpa only [φ,Pi.neg_apply,mul_neg_one] using ((hasDerivAt_id' s).neg.exp.hasDerivWithinAt
      (s := Ioi (exp 1)))
  have inj : InjOn φ (Ioi (exp 1)) := fun _ _ _ _ h => neg_injective (exp_injective h)
  rw [← im, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi der inj]
  have int := (weighted_integrable hn cancel).const_mul
    (coefficient n δ ^ n * (coefficient n δ + 2) ^ m)
  have me : Measurable (moment n δ m) := by
    have h := measurable_source n δ
    unfold moment
    fun_prop
  refine Integrable.mono' int (Measurable.aestronglyMeasurable ?_) ?_
  · unfold φ
    fun_prop
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have pos : 0 ≤ moment n δ m (exp (-s)) := mul_nonneg (by positivity)
    (rpow_nonneg (log_nonneg (one_lt_e.le.trans (le_add_of_nonneg_right (abs_nonneg _)))) _)
  dsimp only [φ, smul_eq_mul]
  rw [abs_neg, abs_of_pos (exp_pos _), Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact polar_bound hn hd hm (le_of_lt hs)

/-- Local form of (1.11a) with the true Haar volume in dimension 2n.
No assumption on a solution, on its modulus, or on its source norm. -/
theorem moment_integrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (dim : Module.finrank ℝ E = 2*n)
    (hn : 2 ≤ n) (hm : (n : ℝ) - 1 ≤ m) :
    IntegrableOn (fun x : E => moment n ((m - n + 1) / n) m ‖x‖)
      (ball 0 (exp (-exp 1))) μ := by
  have hp : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0 : ℝ) < n := by linarith
  rw [integrableOn_fun_norm_addHaar μ (f := moment n ((m - n + 1) / n) m), dim]
  exact moment_integrable_radial hn (div_nonneg (by linarith) hn'.le) (by linarith)
    (by field_simp; ring)
theorem scale {r : ℝ} (hr : 0 < r) (h : r ≤ exp (-exp 1)) :
    exp 1 ≤ -log r := by
  have t := log_le_log hr h
  rw [log_exp] at t
  linarith

theorem primitive_bound (hd : 0 ≤ δ) (hs : exp 1 ≤ s) :
    |primitive δ s| ≤ s := by
  have pos : 0 ≤ primitive δ s :=
    intervalIntegral.integral_nonneg hs fun _ h => (slope_pos δ h.1).le
  have hi := ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hs
    (fun t ht => (slope_deriv δ ht.1).continuousAt.continuousWithinAt)
  have h := intervalIntegral.integral_mono_on hs hi
    (intervalIntegrable_const (c := (1 : ℝ))) (fun _ ht => slope_le_one hd ht.1)
  rw [abs_of_nonneg pos]
  exact h.trans (by simp; linarith [exp_pos 1])

theorem profile_bound (hd : 0 ≤ δ) {r : ℝ} (hr : 0 < r) (h : r ≤ exp (-exp 1)) :
    |profile δ r| ≤ r⁻¹ := by
  refine (primitive_bound hd (scale hr h)).trans ?_
  have le := log_le_sub_one_of_pos (inv_pos.mpr hr)
  rw [log_inv] at le
  linarith

theorem velocity_bound (hd : 0 ≤ δ) {r : ℝ} (hr : 0 < r) (h : r ≤ exp (-exp 1)) :
    |deriv (profile δ) r| ≤ r⁻¹ := by
  have hs := scale hr h
  rw [(profile_deriv δ hr hs).deriv, abs_div, abs_neg, abs_of_pos (slope_pos δ hs),
    abs_of_pos hr, ← one_div]
  exact div_le_div_of_nonneg_right (slope_le_one hd hs) hr.le

private theorem square_radial {f : ℝ → ℝ} (hn : 2 ≤ n)
    (me : AEStronglyMeasurable f (volume.restrict (Ioo 0 (exp (-exp 1)))))
    (bd : ∀ r ∈ Ioo 0 (exp (-exp 1)), |f r| ≤ r⁻¹) :
    IntegrableOn (fun r => r ^ (2*n-1) * (f r)^2) (Ioo 0 (exp (-exp 1))) volume := by
  have hi : IntegrableOn (fun r : ℝ => r ^ (2*n-3)) (Ioo 0 (exp (-exp 1))) volume :=
    ((continuous_id.pow _).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  refine Integrable.mono' hi ((by fun_prop : Measurable (fun r : ℝ => r ^ (2*n-1))).aestronglyMeasurable.mul
    (me.pow 2)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  have hp := hr.1
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← sq_abs (f r)]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (bd r hr) 2)
    (pow_nonneg hp.le _)).trans_eq ?_
  rw [show 2*n-1 = (2*n-3) + 2 by omega, pow_add, inv_pow, mul_assoc, mul_inv_cancel₀
    (pow_ne_zero _ hp.ne'), mul_one]

/-- Local square integrability of the function and the radial gradient.
The estimate is valid also at the unbounded endpoint δ = 0. -/
theorem local_energy {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (dim : Module.finrank ℝ E = 2*n)
    (hn : 2 ≤ n) (hd : 0 ≤ δ) :
    IntegrableOn (fun x : E => profile δ ‖x‖ ^ 2) (ball 0 (exp (-exp 1))) μ ∧
      IntegrableOn (fun x : E => deriv (profile δ) ‖x‖ ^ 2) (ball 0 (exp (-exp 1))) μ := by
  rw [integrableOn_fun_norm_addHaar μ (f := fun r => profile δ r ^ 2),
    integrableOn_fun_norm_addHaar μ (f := fun r => deriv (profile δ) r ^ 2), dim]
  have cont : ContinuousOn (profile δ) (Ioo 0 (exp (-exp 1))) := fun _ hr =>
    (profile_deriv δ hr.1 (scale hr.1 hr.2.le)).continuousAt.continuousWithinAt
  exact ⟨square_radial hn (cont.aestronglyMeasurable measurableSet_Ioo)
      (fun _ h => profile_bound hd h.1 h.2.le),
    square_radial hn (measurable_deriv _).aestronglyMeasurable
      (fun _ h => velocity_bound hd h.1 h.2.le)⟩
/-- The polar flux is assigned its actual limiting value at zero. -/
def flux (n : ℕ) (δ r : ℝ) := -(r ^ (2*n-2)) * slope δ (-log r)

theorem flux_eq (n : ℕ) (hn : 2 ≤ n) {r : ℝ} (hr : 0 < r)
    (hs : exp 1 ≤ -log r) (δ : ℝ) :
    flux n δ r = r ^ (2*n-1) * deriv (profile δ) r := by
  rw [(profile_deriv δ hr hs).deriv, show 2*n-1 = (2*n-2)+1 by omega, pow_succ]
  unfold flux
  field_simp

theorem flux_deriv (hn : 2 ≤ n) {r : ℝ} (hr : 0 < r) (hs : exp 1 ≤ -log r) (δ : ℝ) :
    HasDerivAt (flux n δ) (r ^ (2*n-1) * (2 * source n δ r)) r := by
  have h := slope_deriv δ hs
  have d := ((hasDerivAt_id' r).pow (2*n-2)).neg.mul (h.comp r (hasDerivAt_log hr.ne').neg)
  convert d using 1
  · rfl
  · dsimp only [source, Function.comp_def, Pi.neg_apply, Pi.pow_apply]
    rw [h.deriv, Nat.cast_sub (by omega : 2 ≤ 2*n), Nat.cast_mul, Nat.cast_ofNat,
      show 2*n-1 = (2*n-2-1)+2 by omega, pow_add,
      show 2*n-2 = (2*n-2-1)+1 by omega]
    simp only [Nat.add_sub_cancel, pow_succ]
    field_simp
    ring

theorem flux_continuous (hn : 2 ≤ n) (hd : 0 ≤ δ) {R : ℝ} (hR : R ≤ exp (-exp 1)) :
    ContinuousOn (flux n δ) (Icc 0 R) := by
  intro r hr
  rcases hr.1.eq_or_lt with h | h
  · subst r
    have hk : 2*n-2 ≠ 0 := by omega
    have hz : flux n δ 0 = 0 := by simp [flux,zero_pow hk]
    unfold ContinuousWithinAt
    rw [hz]
    refine squeeze_zero_norm' (a := fun r : ℝ => r^(2*n-2)) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with r ht
      rcases ht.1.eq_or_lt with h | h
      · subst r
        simp [hz,zero_pow hk]
      have hs := scale h (ht.2.trans hR)
      rw [Real.norm_eq_abs, flux, abs_mul, abs_neg, abs_of_pos (pow_pos h _),
        abs_of_pos (slope_pos δ hs)]
      exact mul_le_of_le_one_right (pow_nonneg h.le _) (slope_le_one hd hs)
    · have cont : ContinuousWithinAt (fun r : ℝ => r^(2*n-2)) (Icc 0 R) 0 := by fun_prop
      simpa only [ContinuousWithinAt,zero_pow hk] using cont
  exact (flux_deriv hn h (scale h (hr.2.trans hR)) δ).continuousAt.continuousWithinAt

theorem flux_deriv_integrable (hn : 2 ≤ n) (hd : 0 ≤ δ) {R : ℝ}
    (hp : 0 < R) (hR : R ≤ exp (-exp 1)) :
    IntervalIntegrable (fun r => r ^ (2*n-1) * (2 * source n δ r)) volume 0 R := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hp.le]
  have hi : IntegrableOn (fun r : ℝ => r ^ (2*n-3) * (2 * coefficient n δ)) (Ioc 0 R) volume :=
    (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self
  have me := measurable_source n δ
  refine Integrable.mono' hi (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  have hp' := hr.1
  have hs := scale hp' (hr.2.trans hR)
  have aux := (source_bound hn hd hs rfl hp').trans (div_le_div_of_nonneg_right
    (mul_le_of_le_one_right (coefficient_pos n hd).le (slope_le_one hd hs)) (sq_nonneg _))
  rw [Real.norm_eq_abs, abs_mul,abs_mul,abs_of_pos (pow_pos hp' _),
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left aux zero_le_two)
    (pow_nonneg hp'.le _)).trans_eq ?_
  rw [show 2*n-1 = (2*n-3)+2 by omega, pow_add]
  field_simp

/-- Green's identity after disintegration into rays. The test can be
nonzero at the origin and the only surviving term is the outer flux. -/
theorem weak_ray (hn : 2 ≤ n) (hd : 0 ≤ δ) {R : ℝ} (hp : 0 < R)
    (hR : R ≤ exp (-exp 1)) {v v' : ℝ → ℝ}
    (hv : ∀ r ∈ Icc 0 R, HasDerivAt v (v' r) r)
    (hi : IntervalIntegrable v' volume 0 R) :
    (∫ r in (0 : ℝ)..R, r ^ (2*n-1) *
      (2 * source n δ r * v r + deriv (profile δ) r * v' r)) = flux n δ R * v R := by
  have hc := flux_continuous hn hd hR
  have cv : ContinuousOn v (Icc 0 R) := fun _ h => (hv _ h).continuousAt.continuousWithinAt
  have den := flux_deriv_integrable hn hd hp hR
  have hv₁ := den.mul_continuousOn (by rwa [uIcc_of_le hp.le] : ContinuousOn v (uIcc 0 R))
  have hv₂ := hi.continuousOn_mul (by rwa [uIcc_of_le hp.le] : ContinuousOn (flux n δ) (uIcc 0 R))
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hp.le (hc.mul cv)
    (fun r h => (flux_deriv hn h.1 (scale h.1 (h.2.le.trans hR)) δ).mul (hv r ⟨h.1.le,h.2.le⟩))
    (hv₁.add hv₂)
  have hz : flux n δ 0 = 0 := by simp [flux,zero_pow (show 2*n-2 ≠ 0 by omega)]
  simp only [Pi.mul_apply, hz, zero_mul,sub_zero] at eq
  refine Eq.trans ?_ eq
  rw [intervalIntegral.integral_of_le hp.le,intervalIntegral.integral_of_le hp.le]
  refine setIntegral_congr_fun measurableSet_Ioc ?_
  intro r hr
  dsimp only
  rw [flux_eq n hn hr.1 (scale hr.1 (hr.2.trans hR))]
  ring
end LCMA.LogSharpness
