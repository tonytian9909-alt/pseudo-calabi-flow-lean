module

public import Kahler.LpTruncation
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Positivity

/-! # Dyadic bands in logarithmic height

Tian–Zheng §5.4.3. The partition is in log(e + |f|), with the right
endpoint included. Its finite partial sums first give an exact identity,
then an estimate for the sum of the weighted moments. The latter retains
the tail integral needed at the borderline exponent on a curve.
-/
@[expose] public section
noncomputable section
namespace Kahler.LogBands
open MeasureTheory Filter
open scoped ENNReal Topology

variable {X : Type*} {R b m K : ℝ} {n : ℕ}

def height (f : X → ℝ) (x : X) := Real.log (Real.exp 1 + |f x|)

def band (f : X → ℝ) (b : ℝ) (x : X) :=
  if b < height f x ∧ height f x ≤ 2*b then |f x| else 0

theorem one_le_height (f : X → ℝ) (x : X) : 1 ≤ height f x := by
  unfold height
  exact (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos _)
    (le_add_of_nonneg_right (abs_nonneg _)))

theorem abs_le_exp (f : X → ℝ) {x : X} (hx : height f x ≤ b) : |f x| ≤ Real.exp b := by
  have h := Real.exp_le_exp.mpr hx
  rw [height,Real.exp_log (by positivity)] at h
  exact (le_add_of_nonneg_left (Real.exp_pos _).le).trans h

theorem band_nonneg (f : X → ℝ) (b : ℝ) (x : X) : 0 ≤ band f b x := by
  unfold band
  split
  · exact abs_nonneg _
  · exact le_rfl

theorem band_le_abs (f : X → ℝ) (b : ℝ) (x : X) : band f b x ≤ |f x| := by
  unfold band
  split
  · exact le_rfl
  · exact abs_nonneg _

theorem band_le_exp (f : X → ℝ) (b : ℝ) (x : X) : band f b x ≤ Real.exp (2*b) := by
  unfold band
  split
  · next h => exact abs_le_exp f h.2
  · exact (Real.exp_pos _).le

theorem abs_le (f : X → ℝ) (R : ℝ) (x : X) :
    |f x| ≤ Real.exp R + (if R < height f x then |f x| else 0) := by
  split
  · exact le_add_of_nonneg_left (Real.exp_pos _).le
  · next h => rw [add_zero]; exact abs_le_exp f (not_lt.mp h)

/-- A point at a shared endpoint contributes to the lower interval only.
The scalar y may later stand for an arbitrary power of the source. -/
private theorem partial_interval (y L : ℝ) (hR : 0 < R) (N : ℕ) :
    (∑ j ∈ Finset.range N, if 2^j * R < L ∧ L ≤ 2*(2^j * R) then y else 0) =
      if R < L ∧ L ≤ 2^N * R then y else 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    have lo : R ≤ 2^N * R := le_mul_of_one_le_left hR.le (one_le_pow₀ one_le_two)
    have up : 2^N * R ≤ 2*(2^N * R) := le_mul_of_one_le_left (by positivity) one_le_two
    rw [Finset.sum_range_succ,ih,pow_succ',mul_assoc]
    rcases le_or_gt L (2^N * R) with h | h
    · simp only [h,h.trans up,not_lt.mpr h,and_true,ite_false,add_zero]
    · simp only [not_le.mpr h,h,lo.trans_lt h,and_false,true_and,ite_false,zero_add]

theorem partial_eq (f : X → ℝ) (hR : 0 < R) (N : ℕ) (x : X) :
    (∑ j ∈ Finset.range N, band f (2^j * R) x) =
      if R < height f x ∧ height f x ≤ 2^N * R then |f x| else 0 :=
  partial_interval _ _ hR N

theorem partial_le (f : X → ℝ) (hR : 0 < R) (N : ℕ) (x : X) :
    (∑ j ∈ Finset.range N, band f (2^j * R) x) ≤ |f x| := by
  rw [partial_eq f hR]
  split
  · exact le_rfl
  · exact abs_nonneg _

theorem partial_tendsto (f : X → ℝ) (hR : 0 < R) (x : X) :
    Tendsto (fun N => ∑ j ∈ Finset.range N, band f (2^j * R) x) atTop
      (𝓝 (if R < height f x then |f x| else 0)) := by
  have lim := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).atTop_mul_const hR
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [lim.eventually (eventually_ge_atTop (height f x))] with N h
  rw [partial_eq f hR,if_congr (and_iff_left h) rfl rfl]

theorem hasSum (f : X → ℝ) (hR : 0 < R) (x : X) :
    HasSum (fun j : ℕ => band f (2^j * R) x) (if R < height f x then |f x| else 0) :=
  (hasSum_iff_tendsto_nat_of_nonneg (fun _ => band_nonneg _ _ _) _).mpr (partial_tendsto f hR x)

theorem decompose (f : X → ℝ) (hR : 0 < R) (x : X) :
    |f x| = (if height f x ≤ R then |f x| else 0) + ∑' j : ℕ, band f (2^j * R) x := by
  rw [(hasSum f hR x).tsum_eq]
  rcases le_or_gt (height f x) R with h | h
  · rw [ite_eq_left h,ite_eq_right (not_lt.mpr h),add_zero]
  · rw [ite_eq_right (not_le.mpr h),ite_eq_left h,zero_add]

variable [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}

theorem height_aemeasurable (hf : AEMeasurable f μ) : AEMeasurable (height f) μ :=
  (aemeasurable_const.add hf.norm).log

theorem band_aemeasurable (hf : AEMeasurable f μ) (b : ℝ) : AEMeasurable (band f b) μ := by
  have hc := height_aemeasurable hf
  have hs := (nullMeasurableSet_lt (aemeasurable_const (b := b)) hc).inter
    (nullMeasurableSet_le hc (aemeasurable_const (b := 2*b)))
  have e : band f b = ({a | b < height f a} ∩ {a | height f a ≤ 2*b}).indicator
      (fun x => ‖f x‖) := by
    funext x
    simp [band,Set.indicator]
  rw [e]
  exact hf.norm.indicator₀ hs

theorem band_lpNorm_top_le (hf : AEMeasurable f μ) (b : ℝ) :
    lpNorm (band f b) ∞ μ ≤ Real.exp (2*b) := by
  rw [← toReal_eLpNorm,eLpNorm_exponent_top (band_aemeasurable hf b).aestronglyMeasurable]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound
    (C := Real.exp (2*b)) ?_)).trans_eq (ENNReal.toReal_ofReal (Real.exp_pos _).le)
  exact ae_of_all _ fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (band_nonneg _ _ _)]
    exact band_le_exp _ _ _

/-- Moving the cutoff past every finite height discards an integrable
tail. No uniform control across a family of sources is implied. -/
theorem tail_tendsto (hf : AEMeasurable f μ) {u : X → ℝ} (hu : Integrable u μ) :
    Tendsto (fun R : ℝ => ∫ x in {x | R < height f x}, u x ∂μ) atTop (𝓝 0) := by
  let F := fun R : ℝ => {x | R < height f x}.indicator u
  have meas (R : ℝ) := nullMeasurableSet_lt (aemeasurable_const (b := R))
    (height_aemeasurable hf)
  have lim : Tendsto (fun R => ∫ x, F R x ∂μ) atTop (𝓝 (∫ _ : X, (0:ℝ) ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖u x‖)
      (Eventually.of_forall fun R => (hu.indicator₀ (meas R)).aestronglyMeasurable) _ hu.norm
    · refine ae_of_all _ fun x => tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (height f x)] with R h
      exact (Set.indicator_of_notMem (not_lt.mpr h) u).symm
    · exact Eventually.of_forall fun R => ae_of_all _ fun x => norm_indicator_le_norm_self _ _
  simpa only [F,integral_indicator₀ (meas _),integral_zero] using lim

variable [IsFiniteMeasure μ]

theorem band_memLp (hf : AEMeasurable f μ) (b : ℝ) (p : ℝ≥0∞) : MemLp (band f b) p μ := by
  apply MemLp.of_bound (band_aemeasurable hf b).aestronglyMeasurable (Real.exp (2*b))
  exact ae_of_all _ fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (band_nonneg _ _ _)]
    exact band_le_exp _ _ _

/-- Retain the coefficient b^m inside the integral, before bounding
the moment by a global constant. -/
theorem partial_moment (hf : AEMeasurable f μ) (hn : 0 < n) (hm : 0 ≤ m) (hR : 0 < R)
    (hi : Integrable (fun x => |f x| ^ n * height f x ^ m) μ) (N : ℕ) :
    (∑ j ∈ Finset.range N, (2^j * R) ^ m * ∫ x, band f (2^j * R) x ^ n ∂μ) ≤
      ∫ x in {x | R < height f x}, |f x| ^ n * height f x ^ m ∂μ := by
  have int (t : ℝ) : Integrable (fun x => band f t x ^ n) μ := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (band_nonneg _ _ _)] using
      (band_memLp hf t n).integrable_norm_pow hn.ne'
  have meas := nullMeasurableSet_lt (aemeasurable_const (b := R)) (height_aemeasurable hf)
  have each (j : ℕ) (_ : j ∈ Finset.range N) :
      Integrable (fun x => (2^j * R)^m * band f (2^j * R) x ^ n) μ :=
    (int _).const_mul _
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ each,← integral_indicator₀ meas]
  apply integral_mono (integrable_finsetSum _ each) (hi.indicator₀ meas)
  intro x
  let y := |f x|^n * height f x ^ m
  have nn : 0 ≤ y := mul_nonneg (pow_nonneg (abs_nonneg _) _)
    (Real.rpow_nonneg (zero_le_one.trans (one_le_height f x)) _)
  calc
    _ ≤ ∑ j ∈ Finset.range N,
        if 2^j * R < height f x ∧ height f x ≤ 2*(2^j * R) then y else 0 := by
      refine Finset.sum_le_sum fun j _ => ?_
      unfold band
      split
      · next h =>
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h.1.le hm)
          (pow_nonneg (abs_nonneg _) _)
      · rw [zero_pow hn.ne',mul_zero]
    _ ≤ _ := by
      rw [partial_interval y _ hR]
      by_cases hx : R < height f x
      · rw [Set.indicator_of_mem hx]
        split
        · exact le_rfl
        · exact nn
      · rw [Set.indicator_of_notMem hx,ite_eq_right (fun h => hx h.1)]

/-- Tian–Zheng (5.45a) in integral form, including m = 0. -/
theorem moment_bound (hf : AEMeasurable f μ) (hn : 0 < n) (hm : 0 ≤ m) (hb : 0 < b)
    (hi : Integrable (fun x => |f x| ^ n * height f x ^ m) μ)
    (cap : (∫ x, |f x| ^ n * height f x ^ m ∂μ) ≤ K) :
    b ^ m * (∫ x, band f b x ^ n ∂μ) ≤ K := by
  have nonneg (x : X) : 0 ≤ |f x| ^ n * height f x ^ m :=
    mul_nonneg (pow_nonneg (abs_nonneg _) _)
      (Real.rpow_nonneg (zero_le_one.trans (one_le_height f x)) _)
  have bound := partial_moment hf hn hm hb hi 1
  simp only [Finset.sum_range_one,pow_zero,one_mul] at bound
  exact bound.trans ((setIntegral_le_integral hi (ae_of_all _ nonneg)).trans cap)

theorem lpNorm_pow_eq (hf : AEMeasurable f μ) (hn : 0 < n) (b : ℝ) :
    lpNorm (band f b) n μ ^ n = ∫ x, band f b x ^ n ∂μ := by
  have eq := lpNorm_rpow_eq_integral_abs (Nat.cast_pos.mpr hn) (band_memLp hf b _)
  simpa only [Real.rpow_natCast,ENNReal.ofReal_natCast,abs_of_nonneg (band_nonneg _ _ _)] using eq

/-- The same K as in the logarithmic moment. No division by K is used. -/
theorem lpNorm_le (hf : AEMeasurable f μ) (hn : 0 < n) (hm : 0 ≤ m) (hb : 0 < b)
    (hi : Integrable (fun x => |f x| ^ n * height f x ^ m) μ)
    (cap : (∫ x, |f x| ^ n * height f x ^ m ∂μ) ≤ K) :
    lpNorm (band f b) n μ ≤ K ^ (n:ℝ)⁻¹ * b ^ (-m/n) := by
  have bound := moment_bound hf hn hm hb hi cap
  rw [← lpNorm_pow_eq hf hn] at bound
  have pos := Real.rpow_pos_of_pos hb m
  have hK := (mul_nonneg pos.le (pow_nonneg lpNorm_nonneg _)).trans bound
  apply le_of_pow_le_pow_left₀ hn.ne' (by positivity)
  rw [mul_pow,Real.rpow_inv_natCast_pow hK hn.ne',← Real.rpow_mul_natCast hb.le,
    div_mul_cancel₀ _ (Nat.cast_pos.mpr hn).ne',Real.rpow_neg hb.le,← div_eq_mul_inv]
  exact (le_div_iff₀' pos).mpr bound

/-- Finite-sum form of Remark 5.23. The n = m = 1 bound keeps the
integrable tail, avoiding a divergent sum of uniform constants. -/
theorem curve_bound (hf : AEMeasurable f μ) (hR : 0 < R)
    (hi : Integrable (fun x => |f x| * height f x) μ) (N : ℕ) :
    (∑ j ∈ Finset.range N, (2^j * R) * lpNorm (band f (2^j * R)) 1 μ) ≤
      ∫ x in {x | R < height f x}, |f x| * height f x ∂μ := by
  have one (t : ℝ) : (∫ x, band f t x ∂μ) = lpNorm (band f t) 1 μ := by
    simpa only [Nat.cast_one,pow_one] using (lpNorm_pow_eq hf Nat.one_pos t).symm
  simpa only [pow_one,Real.rpow_one,one] using partial_moment hf Nat.one_pos
    zero_le_one hR (by simpa only [pow_one,Real.rpow_one] using hi) N

theorem curve_sum (hf : AEMeasurable f μ) (hR : 0 < R)
    (hi : Integrable (fun x => |f x| * height f x) μ) :
    Summable (fun j : ℕ => (2^j * R) * lpNorm (band f (2^j * R)) 1 μ) ∧
      (∑' j : ℕ, (2^j * R) * lpNorm (band f (2^j * R)) 1 μ) ≤
        ∫ x in {x | R < height f x}, |f x| * height f x ∂μ := by
  have pos (j : ℕ) : 0 ≤ (2^j * R) * lpNorm (band f (2^j * R)) 1 μ :=
    mul_nonneg (by positivity) lpNorm_nonneg
  exact ⟨summable_of_sum_range_le pos (curve_bound hf hR hi),
    Real.tsum_le_of_sum_range_le pos (curve_bound hf hR hi)⟩

/-- Borderline decay for a fixed source, with no rate assumed for
its L log L tail. -/
theorem curve_tendsto (hf : AEMeasurable f μ)
    (hi : Integrable (fun x => |f x| * height f x) μ) :
    Tendsto (fun R : ℝ => ∑' j : ℕ, (2^j * R) * lpNorm (band f (2^j * R)) 1 μ)
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tail_tendsto hf hi) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
    exact tsum_nonneg fun _ => mul_nonneg (by positivity) lpNorm_nonneg
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
    exact (curve_sum hf hR hi).2

end Kahler.LogBands
