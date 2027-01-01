module
public import LCMA.LogSharpness
public import LCMA.QuotientDirichlet
public import Kahler.ContinuousModulus
public import Kahler.LogBands
import Mathlib.Analysis.Normed.Module.RCLike.Real
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The logarithmic examples on a flat quotient

A quadratic correction makes the radial derivative zero at the edge
of the chosen ball. The extension by the boundary value then satisfies
the weak equation with no surface charge. The correction is bounded
and does not change the critical behavior of the modulus at zero.
-/
@[expose] public section
noncomputable section
namespace LCMA.LogSharpness
open Real MeasureTheory Set Filter Topology Metric SmallQuotientBall Kahler.LogBands
open scoped ContDiff

variable {R δ m γ : ℝ} {n : ℕ}

def correction (δ R : ℝ) := slope δ (-log R) / R^2

def adjusted (n : ℕ) (δ R r : ℝ) := source n δ r + n * correction δ R

def gradient (δ R r : ℝ) := deriv (profile δ) r + correction δ R * r

def radial (δ R r : ℝ) :=
  if r = 0 then value δ else profile δ r + correction δ R / 2 * r^2

theorem radial_deriv {r : ℝ} (hr : 0 < r) (hs : exp 1 ≤ -log r) (δ R : ℝ) :
    HasDerivAt (radial δ R) (gradient δ R r) r := by
  have hp := profile_deriv δ hr hs
  have hg := hp.add (((hasDerivAt_id' r).pow 2).const_mul (correction δ R / 2))
  rw [gradient,hp.deriv]
  have d : HasDerivAt (fun x => profile δ x + correction δ R / 2 * x^2)
      (-slope δ (-log r) / r + correction δ R * r) r := by
    convert hg using 1
    norm_num
    ring
  refine d.congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hr] with t ht
  simp [radial,ht.ne']

theorem gradient_boundary (δ : ℝ) (hr : 0 < R) (hs : R ≤ exp (-exp 1)) :
    gradient δ R R = 0 := by
  unfold gradient correction
  rw [(profile_deriv δ hr (scale hr hs)).deriv]
  field_simp
  ring

theorem radial_continuous (hd : 0 < δ) (hs : R ≤ exp (-exp 1)) :
    ContinuousOn (radial δ R) (Icc 0 R) := by
  intro r h
  rcases h.1.eq_or_lt with l | l
  · subst r
    have cont : ContinuousWithinAt (radial δ R) (Ioi 0) 0 := by
      unfold ContinuousWithinAt
      rw [show radial δ R 0 = value δ by simp [radial]]
      have lim : Tendsto (fun r : ℝ => correction δ R / 2 * r^2) (𝓝[>] 0) (𝓝 0) := by
        have c : ContinuousWithinAt (fun r : ℝ => correction δ R / 2 * r^2) (Ioi 0) 0 := by fun_prop
        simpa [ContinuousWithinAt] using c
      have lim' := (profile_limit hd).add lim
      rw [add_zero] at lim'
      refine lim'.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp [radial,(mem_Ioi.mp ht).ne']
    exact cont.insert.mono (fun _ h => h.1.eq_or_lt.imp Eq.symm id)
  exact (radial_deriv l (scale l (h.2.trans hs)) δ R).continuousAt.continuousWithinAt

theorem adjusted_ray (hn : 2 ≤ n) (hd : 0 ≤ δ) (hr : 0 < R) (hs : R ≤ exp (-exp 1))
    {v v' : ℝ → ℝ} (hv : ∀ r ∈ Icc 0 R, HasDerivAt v (v' r) r)
    (hi : IntervalIntegrable v' volume 0 R) :
    (∫ r in (0 : ℝ)..R, r ^ (2*n-1) *
      (2 * adjusted n δ R r * v r + gradient δ R r * v' r)) = 0 := by
  let c := correction δ R
  have d : ∀ r ∈ uIcc 0 R, HasDerivAt (fun t => c * t ^ (2*n)) (c * (2*(n : ℝ)) * r ^ (2*n-1)) r := by
    intro r _
    convert ((hasDerivAt_id' r).pow (2*n)).const_mul c using 1
    norm_num
    ring
  have hv' : ∀ r ∈ uIcc 0 R, HasDerivAt v (v' r) r := by rwa [uIcc_of_le hr.le]
  have cv : ContinuousOn v (uIcc 0 R) := fun r h => (hv' r h).continuousAt.continuousWithinAt
  have cc : Continuous (fun r : ℝ => c * (2*(n : ℝ)) * r ^ (2*n-1)) := by fun_prop
  have cij := cc.intervalIntegrable (μ := volume) 0 R
  have qi := (cij.mul_continuousOn cv).add (hi.continuousOn_mul
    (by fun_prop : ContinuousOn (fun t => c * t ^ (2*n)) (uIcc 0 R)))
  have quad := intervalIntegral.integral_deriv_mul_eq_sub d hv' cij hi
  have e := weak_ray hn hd hr hs hv hi
  have oi : IntervalIntegrable (fun r => r ^ (2*n-1) *
      (2 * source n δ r * v r + deriv (profile δ) r * v' r)) volume 0 R := by
    have hc := flux_continuous hn hd hs
    have den := flux_deriv_integrable hn hd hr hs
    have aux := (den.mul_continuousOn cv).add (hi.continuousOn_mul
      (by rwa [uIcc_of_le hr.le] : ContinuousOn (flux n δ) (uIcc 0 R)))
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le] at aux ⊢
    refine aux.congr_fun ?_ measurableSet_Ioc
    intro r h
    dsimp only
    rw [flux_eq n hn h.1 (scale h.1 (h.2.trans hs))]
    ring
  have cancel : flux n δ R * v R + (c * R^(2*n) * v R - c * 0^(2*n) * v 0) = 0 := by
    rw [flux_eq n hn hr (scale hr hs),zero_pow (by omega : 2*n ≠ 0)]
    have z := gradient_boundary δ hr hs
    unfold gradient at z
    change deriv (profile δ) R + c * R = 0 at z
    rw [eq_neg_of_add_eq_zero_left z,show R^(2*n) = R^(2*n-1)*R by
      rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ 2*n)]]
    ring
  rw [← e,← quad,← intervalIntegral.integral_add oi qi] at cancel
  refine Eq.trans ?_ cancel
  apply intervalIntegral.integral_congr
  intro r _
  dsimp only [adjusted,gradient,c]
  rw [show r^(2*n) = r^(2*n-1)*r by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ 2*n)]]
  ring

private def weight (n : ℕ) (m x : ℝ) := |x|^n * log (exp 1 + |x|)^m

private theorem weight_nonneg (n : ℕ) (m x : ℝ) : 0 ≤ weight n m x :=
  mul_nonneg (by positivity) (rpow_nonneg (zero_le_one.trans (one_le_height id x)) _)

private theorem double_bound (n : ℕ) (hm : 0 ≤ m) {x y : ℝ} (h : |x| ≤ 2 * |y|) :
    weight n m x ≤ ((2 : ℝ)^n * (2 : ℝ)^m) * weight n m y := by
  have h₁ : 1 ≤ log (exp 1 + |x|) := one_le_height id x
  have h₂ : 1 ≤ log (exp 1 + |y|) := one_le_height id y
  have hl : log (exp 1 + |x|) ≤ 2 * log (exp 1 + |y|) := by
    refine (log_le_log (by positivity) (show exp 1 + |x| ≤ 2 * (exp 1 + |y|) by
      linarith [exp_pos 1])).trans ?_
    rw [log_mul (by norm_num) (by positivity)]
    linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hx : 0 ≤ log (exp 1 + |x|) := by linarith
  refine (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) h n) (rpow_le_rpow hx hl hm)
    (rpow_nonneg hx _) (by positivity)).trans_eq ?_
  rw [mul_pow,mul_rpow (by norm_num) (zero_le_one.trans h₂)]
  unfold weight
  ring

private theorem weight_add (n : ℕ) (hm : 0 ≤ m) (x y : ℝ) :
    weight n m (x+y) ≤ ((2 : ℝ)^n * (2 : ℝ)^m) * (weight n m x + weight n m y) := by
  rcases le_total |x| |y| with h | h
  · exact (double_bound n hm ((abs_add_le x y).trans (by linarith : |x| + |y| ≤ 2 * |y|))).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (weight_nonneg _ _ _)) (by positivity))
  exact (double_bound n hm ((abs_add_le x y).trans (by linarith : |x| + |y| ≤ 2 * |x|))).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (weight_nonneg _ _ _)) (by positivity))

theorem measurable_adjusted (n : ℕ) (δ R : ℝ) : Measurable (adjusted n δ R) :=
  (measurable_source n δ).add measurable_const

section Normed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  (ν : Measure E) [ν.IsAddHaarMeasure]

theorem adjusted_integrable (dim : Module.finrank ℝ E = 2*n) (hn : 2 ≤ n)
    (hd : 0 ≤ δ) (hr : 0 < R) (hs : R ≤ exp (-exp 1)) :
    IntegrableOn (fun x : E => adjusted n δ R ‖x‖) (ball 0 R) ν := by
  have h : IntegrableOn (fun x : E => source n δ ‖x‖) (ball 0 R) ν := by
    rw [integrableOn_fun_norm_addHaar ν (f := source n δ),dim]
    have hi := flux_deriv_integrable hn hd hr hs
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le] at hi
    refine (IntegrableOn.mono_set (hi.const_mul (1/2 : ℝ)) Ioo_subset_Ioc_self).congr_fun ?_ measurableSet_Ioo
    intro r _
    simp only [smul_eq_mul]
    ring
  exact h.add (integrableOn_const measure_ball_lt_top.ne)

theorem gradient_integrable (dim : Module.finrank ℝ E = 2*n) (hn : 2 ≤ n)
    (hd : 0 ≤ δ) (hs : R ≤ exp (-exp 1)) :
    IntegrableOn (fun x : E => gradient δ R ‖x‖) (ball 0 R) ν := by
  have : IsFiniteMeasure (ν.restrict (ball 0 R)) := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have sq := (local_energy ν dim hn hd).2.mono_set (ball_subset_ball hs)
  have h2 : MemLp (fun x : E => deriv (profile δ) ‖x‖) 2 (ν.restrict (ball 0 R)) :=
    (memLp_two_iff_integrable_sq ((measurable_deriv _).comp measurable_norm).aestronglyMeasurable).mpr sq
  have co : Continuous (fun x : E => correction δ R * ‖x‖) := by fun_prop
  exact (h2.integrable (by norm_num)).add
    ((co.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E) R)).mono_set ball_subset_closedBall)

variable {Γ : AddSubgroup E} [IsClosed (Γ : Set E)]
  [MeasurableSpace (E ⧸ Γ)] [BorelSpace (E ⧸ Γ)] [CompactSpace (E ⧸ Γ)]
  {μ : Measure (E ⧸ Γ)} [μ.IsAddHaarMeasure]
local notation "q" => QuotientAddGroup.mk' Γ
local notation "B" => ball (0 : E ⧸ Γ) R

def forcing (n : ℕ) (δ R : ℝ) (x : E ⧸ Γ) : ℝ :=
  (ball (0 : E ⧸ Γ) R).indicator (fun y => adjusted n δ R ‖y‖) x

include ν in
theorem forcing_integrable (dim : Module.finrank ℝ E = 2*n) (hn : 2 ≤ n)
    (hd : 0 ≤ δ) (hr : 0 < R) (hs : R ≤ exp (-exp 1)) (hc : Chart Γ R) :
    Integrable (forcing n δ R) μ := by
  apply IntegrableOn.integrable_indicator _ measurableSet_ball
  rw [integrable_radial_iff Γ ν μ hc hr (measurable_adjusted n δ R)]
  exact adjusted_integrable ν dim hn hd hr hs

theorem forcing_green (dim : Module.finrank ℝ E = 2*n) (hn : 2 ≤ n)
    (hd : 0 ≤ δ) (hr : 0 < R) (hs : R ≤ exp (-exp 1)) (hc : Chart Γ R)
    {ξ : E ⧸ Γ → ℝ} (ct : Continuous ξ) (sm : ContDiff ℝ 1 (ξ ∘ q)) :
    2 * (∫ x, forcing n δ R x * ξ x ∂μ) + dirichlet Γ ν μ R (gradient δ R) ξ = 0 := by
  have eq : (fun x : E ⧸ Γ => forcing n δ R x * ξ x) =
      (B).indicator (fun x => adjusted n δ R ‖x‖ * ξ x) := by
    ext x
    by_cases hx : x ∈ B <;> simp [forcing,hx]
  rw [eq,integral_indicator measurableSet_ball]
  refine green Γ ν μ hc hr (measurable_adjusted n δ R)
    (adjusted_integrable ν dim hn hd hr hs) (gradient_integrable ν dim hn hd hs) ?_ ct sm
  rw [dim]
  exact fun _ _ v v' => adjusted_ray hn hd hr hs v v'

include ν in
theorem forcing_centered (dim : Module.finrank ℝ E = 2*n) (hn : 2 ≤ n)
    (hd : 0 ≤ δ) (hr : 0 < R) (hs : R ≤ exp (-exp 1)) (hc : Chart Γ R) :
    (∫ x, forcing n δ R x ∂μ) = 0 := by
  have eq := forcing_green ν dim hn hd hr hs hc (μ := μ) (ξ := fun _ => 1)
    continuous_const contDiff_const
  simpa [dirichlet,Function.comp_def] using eq

include ν in
/-- The actual global integrability hypothesis of (1.11a) on the quotient. -/
theorem forcing_moment (dim : Module.finrank ℝ E = 2*n) (hn : 2 ≤ n) (hm : (n : ℝ)-1 ≤ m)
    (hr : 0 < R) (hs : R ≤ exp (-exp 1)) (hc : Chart Γ R) :
    let f := forcing (Γ := Γ) n ((m - n + 1) / n) R
    Integrable (fun x => |f x|^n * height f x ^ m) μ := by
  let d := (m - n + 1) / n
  let c := (n : ℝ) * correction d R
  have hm' : 0 ≤ m := by
    have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hm₁ := (moment_integrable ν dim hn hm).mono_set (ball_subset_ball hs)
  have hc' : IntegrableOn (fun _ : E => weight n m c) (ball 0 R) ν :=
    integrableOn_const measure_ball_lt_top.ne
  have me : Measurable (fun r => weight n m (adjusted n d R r)) := by
    have h := measurable_adjusted n d R
    unfold weight
    fun_prop
  have hi : IntegrableOn (fun x : E => weight n m (adjusted n d R ‖x‖)) (ball 0 R) ν := by
    refine Integrable.mono' ((hm₁.add hc').const_mul ((2 : ℝ)^n * (2 : ℝ)^m))
      (me.comp measurable_norm).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (weight_nonneg _ _ _)]
    exact weight_add n hm' _ _
  have hp := (integrable_radial_iff Γ ν μ hc hr me).mpr hi
  apply (hp.integrable_indicator measurableSet_ball).congr
  filter_upwards with x
  by_cases hx : x ∈ B <;> simp [weight,forcing,height,hx,d,zero_pow (show n ≠ 0 by omega)]

/-- Constant extension across the outer sphere. -/
def potential (δ R : ℝ) (x : E ⧸ Γ) := radial δ R (min ‖x‖ R)

omit [NormedSpace ℝ E] [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [IsClosed (Γ : Set E)] [MeasurableSpace (E ⧸ Γ)] [BorelSpace (E ⧸ Γ)] [CompactSpace (E ⧸ Γ)] in
theorem potential_continuous (hd : 0 < δ) (hr : 0 < R) (hs : R ≤ exp (-exp 1)) :
    Continuous (potential (Γ := Γ) δ R) :=
  (radial_continuous hd hs).comp_continuous (continuous_norm.min continuous_const)
    (fun _ => ⟨le_min (norm_nonneg _) hr.le,min_le_right _ _⟩)

omit [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [IsClosed (Γ : Set E)] [MeasurableSpace (E ⧸ Γ)] [BorelSpace (E ⧸ Γ)] [CompactSpace (E ⧸ Γ)] in
theorem lift_deriv {θ : E} (hθ : ‖θ‖ = 1) {r : ℝ} (hr : 0 < r) (hlt : r < R)
    (hs : R ≤ exp (-exp 1)) (hc : Chart Γ R) (δ : ℝ) :
    HasDerivAt (fun t : ℝ => potential δ R (q (t • θ))) (gradient δ R r) r := by
  refine (radial_deriv hr (scale hr (hlt.le.trans hs)) δ R).congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hr,eventually_lt_nhds hlt] with t ht ht'
  have h : ‖t • θ‖ = t := by simp [norm_smul,hθ,abs_of_pos ht]
  change radial δ R (min ‖((t • θ : E) : E ⧸ Γ)‖ R) = _
  rw [hc _ (by linarith),h,min_eq_left ht'.le]

private theorem negligible (γ c : ℝ) :
    Tendsto (fun r : ℝ => log (exp 1 / r) ^ γ * (c * r^2)) (𝓝[>] 0) (𝓝 0) := by
  have h := tendsto_inv_nhdsGT_zero.const_mul_atTop (exp_pos 1)
  have t := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero γ 2 (by norm_num)).comp
    (tendsto_log_atTop.comp h)
  have lt := t.const_mul (c * exp 1 ^ 2)
  rw [mul_zero] at lt
  refine lt.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hp := mem_Ioi.mp hr
  dsimp only [Function.comp_def]
  rw [div_eq_mul_inv, neg_mul, exp_neg, two_mul, exp_add, exp_log (by positivity)]
  field_simp

omit [IsClosed (Γ : Set E)] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace (E ⧸ Γ)] [BorelSpace (E ⧸ Γ)] in
/-- Failure of every larger exponent for the *full* continuous
modulus on the quotient, after any additive normalization. -/
theorem potential_sharp (hd : 0 < δ) (hg : δ < γ) (hr : 0 < R) (hs : R ≤ exp (-exp 1))
    (hc : Chart Γ R) (c : ℝ) :
    let u : C(E ⧸ Γ, ℝ) := ⟨fun x => potential δ R x - c,
      (potential_continuous hd hr hs).sub continuous_const⟩
    Tendsto (fun r => log (exp 1 / r) ^ γ * Kahler.continuousModulus u r) (𝓝[>] 0) atTop := by
  intro u
  have pc := div_pos (slope_pos δ (scale hr hs)) (sq_pos_of_pos hr)
  have cp : 0 < correction δ R / 2 := half_pos pc
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (eventually_lt_nhds hr), (exponent_sharp hd hg).eventually (eventually_ge_atTop (b+1)),
    (negligible γ (correction δ R / 2)).eventually (eventually_lt_nhds zero_lt_one)]
    with t ht ht' high low
  have tp := mem_Ioi.mp ht
  obtain ⟨y,hy⟩ := exists_norm_eq E tp.le
  have ey : ‖(y : E ⧸ Γ)‖ = t := (hc y (by linarith)).trans hy
  have pair := Kahler.le_continuousModulus u (show dist 0 (y : E ⧸ Γ) ≤ t by simp [ey])
  have inc : |value δ - (profile δ t + correction δ R / 2 * t^2)| ≤
      Kahler.continuousModulus u t := by
    simpa [u,potential,ey,min_eq_left ht'.le,min_eq_left hr.le,radial,tp.ne'] using pair
  have est : |value δ - profile δ t| ≤ Kahler.continuousModulus u t + correction δ R / 2 * t^2 := by
    refine le_trans ?_ (add_le_add_left inc _)
    rw [← abs_of_pos (mul_pos cp (sq_pos_of_pos tp))]
    exact (abs_sub_le _ (profile δ t + correction δ R / 2 * t^2) _).trans_eq
      (by simp [abs_of_pos cp])
  have pos : 0 ≤ log (exp 1 / t) := by
    rw [log_div (exp_pos _).ne' tp.ne',log_exp]
    linarith [scale tp (ht'.le.trans hs), exp_pos 1]
  have key := mul_le_mul_of_nonneg_left est (rpow_nonneg pos γ)
  linarith only [high,low,key]

omit [NormedSpace ℝ E] [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [CompactSpace (E ⧸ Γ)] in
theorem potential_unbounded [NullSingletonClass μ] (hr : 0 < R) (hs : R ≤ exp (-exp 1))
    (c M : ℝ) : ¬ ∀ᵐ x ∂μ, |potential 0 R x - c| ≤ M := by
  intro bd
  have pc : 0 < correction 0 R := div_pos (slope_pos _ (scale hr hs)) (sq_pos_of_pos hr)
  apply endpoint_not_ae_bounded (μ := μ) 0 hr 0 (M + |c|)
  filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae bd,
    ae_restrict_of_ae (μ.ae_ne 0)] with x hx hx' nz
  rw [mem_ball,dist_zero_right] at hx
  rw [dist_zero_right,sub_zero,abs_of_nonneg]
  · simp only [potential,min_eq_left hx.le,radial,norm_ne_zero_iff.mpr nz,ite_false] at hx'
    linarith [(abs_le.mp hx').2,le_abs_self c,mul_nonneg (half_pos pc).le (sq_nonneg ‖x‖)]
  exact intervalIntegral.integral_nonneg (scale (norm_pos_iff.mpr nz) (hx.le.trans hs))
    (fun _ h => (slope_pos 0 h.1).le)

omit [Nontrivial E] in
include ν in
private theorem local_L2 (hr : 0 < R) (hc : Chart Γ R) {g : ℝ → ℝ} (me : Measurable g)
    (hi : IntegrableOn (fun x : E => (g ‖x‖)^2) (ball 0 R) ν) :
    MemLp (fun x : E ⧸ Γ => g ‖x‖) 2 (μ.restrict B) := by
  apply (memLp_two_iff_integrable_sq (me.comp measurable_norm).aestronglyMeasurable).mpr
  exact (integrable_radial_iff Γ ν μ hc hr (f := fun r => (g r)^2) (by fun_prop)).mpr hi

include ν in
theorem potential_L2 [NullSingletonClass μ] (dim : Module.finrank ℝ E = 2*n) (hn : 2 ≤ n)
    (hd : 0 ≤ δ) (hr : 0 < R) (hs : R ≤ exp (-exp 1)) (hc : Chart Γ R) :
    MemLp (potential δ R) 2 μ := by
  classical
  let g := (Ioo 0 R).indicator (profile δ)
  have cg : ContinuousOn (profile δ) (Ioo 0 R) :=
    fun r h => (profile_deriv δ h.1 (scale h.1 (h.2.le.trans hs))).continuousAt.continuousWithinAt
  have me : Measurable g := by
    convert cg.measurable_piecewise continuous_zero.continuousOn measurableSet_Ioo using 1
    ext x
    by_cases h : x ∈ Ioo 0 R <;> simp only [g,indicator,piecewise,h,ite_true,ite_false,Pi.zero_apply]
  have hi : IntegrableOn (fun x : E => (g ‖x‖)^2) (ball 0 R) ν := by
    apply ((local_energy ν dim hn hd).1.mono_set (ball_subset_ball hs)).congr
    filter_upwards [ae_restrict_mem measurableSet_ball,ae_restrict_of_ae (ν.ae_ne 0)] with x hx ne
    rw [mem_ball,dist_zero_right] at hx
    simp [g,hx,norm_pos_iff.mpr ne]
  have hg := local_L2 ν (μ := μ) hr hc me hi
  have cq : Continuous (fun x : E ⧸ Γ => correction δ R / 2 * ‖x‖^2) := by fun_prop
  have hq : MemLp (fun x : E ⧸ Γ => correction δ R / 2 * ‖x‖^2) 2 (μ.restrict B) :=
    cq.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  apply (MemLp.piecewise measurableSet_ball.nullMeasurableSet (hg.add hq)
    (memLp_const (radial δ R R))).ae_eq
  filter_upwards [μ.ae_ne 0] with x ne
  by_cases hx : ‖x‖ < R
  · simp [potential,Set.piecewise,g,hx,min_eq_left hx.le,radial,norm_pos_iff.mpr ne,ne]
  simp [potential,Set.piecewise,hx,min_eq_right (le_of_not_gt hx)]

include ν in
theorem gradient_L2 (dim : Module.finrank ℝ E = 2*n) (hn : 2 ≤ n)
    (hd : 0 ≤ δ) (hr : 0 < R) (hs : R ≤ exp (-exp 1)) (hc : Chart Γ R) :
    MemLp ((B).indicator (fun y => gradient δ R ‖y‖)) 2 μ := by
  have hg := local_L2 ν (μ := μ) hr hc (measurable_deriv (profile δ))
    ((local_energy ν dim hn hd).2.mono_set (ball_subset_ball hs))
  have cq : Continuous (fun x : E ⧸ Γ => correction δ R * ‖x‖) := by fun_prop
  have hq : MemLp (fun x : E ⧸ Γ => correction δ R * ‖x‖) 2 (μ.restrict B) :=
    cq.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr (hg.add hq)

end Normed

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  (ν : Measure E) [ν.IsAddHaarMeasure]
  {Γ : AddSubgroup E} [IsClosed (Γ : Set E)]
  [MeasurableSpace (E ⧸ Γ)] [BorelSpace (E ⧸ Γ)] [CompactSpace (E ⧸ Γ)]
  {μ : Measure (E ⧸ Γ)} [μ.IsAddHaarMeasure]
local notation "q" => QuotientAddGroup.mk' Γ

/-- The endpoint and optimal modulus in one flat quotient. The solution,
source and radial derivative are explicit. The weak identity is tested
against all C¹ periodic lifts in the injectivity chart. -/
theorem quotient_example [DiscreteTopology Γ] [IsProbabilityMeasure μ]
    (dim : Module.finrank ℝ E = 2*n) (hn : 2 ≤ n) (hm : (n : ℝ)-1 ≤ m) :
    let d := (m - n + 1) / n
    ∃ R : ℝ, 0 < R ∧ R ≤ exp (-exp 1) ∧ Chart Γ R ∧
      let f := forcing (Γ := Γ) n d R
      let u : E ⧸ Γ → ℝ := fun x => potential d R x - ∫ y, potential d R y ∂μ
      Integrable f μ ∧ (∫ x, f x ∂μ) = 0 ∧
      Integrable (fun x => |f x|^n * height f x ^ m) μ ∧
      MemLp u 2 μ ∧ (∫ x, u x ∂μ) = 0 ∧
      MemLp ((ball (0 : E ⧸ Γ) R).indicator (fun x => gradient d R ‖x‖)) 2 μ ∧
      (∀ v : E, MemLp (directional u v) 2 μ ∧
        ∀ ξ : E ⧸ Γ → ℝ, Continuous ξ → ContDiff ℝ 1 (ξ ∘ q) →
          (∫ x, u x * directional ξ v x ∂μ) = -∫ x, directional u v x * ξ x ∂μ) ∧
      (∀ θ : E, ‖θ‖ = 1 → ∀ r ∈ Ioo 0 R,
        HasDerivAt (fun t : ℝ => u (q (t • θ))) (gradient d R r) r) ∧
      (∀ ξ : E ⧸ Γ → ℝ, Continuous ξ → ContDiff ℝ 1 (ξ ∘ q) →
        2 * (∫ x, f x * ξ x ∂μ) + dirichlet Γ ν μ R (gradient d R) ξ = 0) ∧
      (m = (n : ℝ) - 1 → ∀ M : ℝ, ¬ ∀ᵐ x ∂μ, |u x| ≤ M) ∧
      ((n : ℝ) - 1 < m → ∃ v : C(E ⧸ Γ, ℝ), ⇑v = u ∧ ∀ γ : ℝ, d < γ →
        Tendsto (fun r => log (exp 1 / r) ^ γ * Kahler.continuousModulus v r)
          (𝓝[>] 0) atTop) := by
  intro d
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd : 0 ≤ d := div_nonneg (by linarith) hn'.le
  obtain ⟨R,hr,hs,hc⟩ := exists_chart Γ (exp_pos (-exp 1))
  have : NullSingletonClass μ := null_singleton Γ ν μ hc hr
  have p := potential_L2 ν (μ := μ) dim hn hd hr hs hc
  let c := ∫ y, potential d R y ∂μ
  refine ⟨R,hr,hs,hc,forcing_integrable ν dim hn hd hr hs hc,
    forcing_centered ν dim hn hd hr hs hc,forcing_moment ν dim hn hm hr hs hc,
    p.sub (memLp_const c),?_,gradient_L2 ν dim hn hd hr hs hc,?_,?_,
    (fun _ ct sm => forcing_green ν dim hn hd hr hs hc ct sm),?_,?_⟩
  · rw [integral_sub (p.integrable (by norm_num)) (integrable_const _)]
    simp
  · exact clipped_weak ν hc hr (by omega)
      (fun r h => radial_deriv h.1 (scale h.1 (h.2.trans hs)) d R)
      (gradient_boundary d hr hs) (gradient_L2 ν dim hn hd hr hs hc) c (p.sub (memLp_const c))
  · exact fun θ hθ r h => (lift_deriv hθ h.1 h.2 hs hc d).sub_const c
  · intro h M
    have z : d = 0 := by unfold d; rw [h]; ring
    rw [z]
    exact potential_unbounded hr hs _ _
  intro h
  have pos : 0 < d := div_pos (by linarith) hn'
  exact ⟨⟨_, (potential_continuous pos hr hs).sub (continuous_const (y := c))⟩,
    rfl,fun _ hg => potential_sharp pos hg hr hs hc c⟩

/-- Proposition 5.24 for a compact flat quotient of real dimension
2n with its Haar probability. The first identity gives W¹,² derivatives.
The second is the weak equation for Δ = (1/2) Δ_real in every orthonormal
frame. Both use arbitrary C¹ periodic tests. The limit is over all
positive real distances, for the actual continuous modulus. -/
theorem proposition_5_24 [DiscreteTopology Γ] [IsProbabilityMeasure μ]
    (dim : Module.finrank ℝ E = 2*n) (hn : 2 ≤ n) (hm : (n : ℝ)-1 ≤ m) :
    ∃ f u : E ⧸ Γ → ℝ,
      Integrable f μ ∧ (∫ x, f x ∂μ) = 0 ∧
      Integrable (fun x => |f x|^n * log (exp 1 + |f x|) ^ m) μ ∧
      (∃ K : ℝ, 0 ≤ K ∧ (∫ x, |f x|^n * log (exp 1 + |f x|) ^ m ∂μ) ≤ K) ∧
      MemLp u 2 μ ∧ (∫ x, u x ∂μ) = 0 ∧
      (∀ v : E, MemLp (directional u v) 2 μ ∧
        ∀ ξ : E ⧸ Γ → ℝ, ContDiff ℝ 1 (ξ ∘ q) →
          (∫ x, u x * directional ξ v x ∂μ) = -∫ x, directional u v x * ξ x ∂μ) ∧
      (∀ b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E,
        ∀ ξ : E ⧸ Γ → ℝ, ContDiff ℝ 1 (ξ ∘ q) →
          2 * (∫ x, f x * ξ x ∂μ) +
            (∫ x, ∑ i, directional u (b i) x * directional ξ (b i) x ∂μ) = 0) ∧
      (m = (n : ℝ) - 1 → ¬ MemLp u ⊤ μ) ∧
      ((n : ℝ) - 1 < m → ∃ v : C(E ⧸ Γ, ℝ), ⇑v = u ∧ ∀ γ : ℝ, (m-n+1)/n < γ →
        Tendsto (fun r => log (exp 1 / r) ^ γ * Kahler.continuousModulus v r)
          (𝓝[>] 0) atTop) := by
  let d := (m - n + 1) / n
  let ν₀ : Measure E := Measure.addHaar
  obtain ⟨R,hr,hs,hc,int,zero,moment,l2,center,_,du,_,weak,critical,sharp⟩ :=
    quotient_example ν₀ (μ := μ) dim hn hm
  let c := ∫ y, potential d R y ∂μ
  refine ⟨forcing n d R,fun x => potential d R x - c,int,zero,moment,⟨_,abs_nonneg _,le_abs_self _⟩,l2,center,
    fun v => ⟨(du v).1, fun ξ sm => (du v).2 ξ
      ((QuotientAddGroup.isQuotientMap_mk Γ).continuous_iff.mpr sm.continuous) sm⟩,
    ?_,?_,sharp⟩
  case refine_2 =>
    intro h htop
    have fin := htop.eLpNorm_lt_top
    apply critical h (eLpNorm (fun x => potential d R x - c) ⊤ μ).toReal
    filter_upwards [ae_le_eLpNormEssSup (f := fun x => potential d R x - c) (μ := μ)]
      with x hx
    have le := ENNReal.toReal_mono fin.ne (hx.trans eLpNormEssSup_le_eLpNorm_top)
    simpa [Real.eNorm_eq_ofReal_abs] using le
  intro b ξ sm
  have ct : Continuous ξ := (QuotientAddGroup.isQuotientMap_mk Γ).continuous_iff.mpr sm.continuous
  have eq := directional_pairing ν₀ (μ := μ) hc hr
    (fun r h => radial_deriv h.1 (scale h.1 (h.2.trans hs)) d R)
    (gradient_boundary d hr hs) b c sm
  exact (congrArg (fun z => 2 * (∫ x, forcing n d R x * ξ x ∂μ) + z) eq).trans
    (weak ξ ct sm)

end LCMA.LogSharpness
