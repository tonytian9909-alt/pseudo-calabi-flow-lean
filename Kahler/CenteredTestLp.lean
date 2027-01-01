module

public import Kahler.TestLpDensity
import Mathlib.Tactic.Linarith

/-! # Uniformly bounded, mean-zero fourth-order approximations

Projection onto the interval [−K,K] does not increase the Lᵖ error.
Subtracting the mean then costs at most that error again. Only after
these two operations do we approximate the continuous function by a
fourth-order test, preserving the mean exactly. A final rescaling restores
the original pointwise bound at a cost of at most the excess.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Filter
open scoped ENNReal Topology

variable {X : Type*} {p : ℝ≥0∞} [Fact (1 ≤ p)] {K ε : ℝ}

/-- On a probability space, the mean is a contraction in every Lᵖ, p ≥ 1. -/
theorem abs_integral_sub_le_dist_lp [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] (F G : Lp ℝ p μ) :
    |(∫ x, F x ∂μ) - ∫ x, G x ∂μ| ≤ dist F G := by
  have h : 1 ≤ p := Fact.out
  rw [← integral_sub ((Lp.memLp F).integrable h) ((Lp.memLp G).integrable h)]
  have eq : (fun x => F x - G x) =ᵐ[μ] ⇑(F - G) := (Lp.coeFn_sub F G).symm
  rw [integral_congr_ae eq, ← Real.norm_eq_abs, dist_eq_norm_sub]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable _),
    ← eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _), Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) (eLpNorm_le_eLpNorm_of_exponent_le h)

variable [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Retain the essential bound pointwise on the continuous approximant. -/
theorem exists_bounded_continuous_toLp {μ : Measure X} [IsFiniteMeasure μ]
    (hp : p ≠ ∞) {F : Lp ℝ p μ} (hK : 0 ≤ K) (bound : ∀ᵐ x ∂μ, |F x| ≤ K)
    (he : 0 < ε) :
    ∃ u : C(X, ℝ), (∀ x, |u x| ≤ K) ∧ dist F (ContinuousMap.toLp p μ ℝ u) < ε := by
  obtain ⟨v, hv⟩ := Metric.denseRange_iff.mp (ContinuousMap.toLp_denseRange ℝ μ ℝ hp) F ε he
  have le := neg_le_self hK
  let u : C(X, ℝ) := ⟨fun x => Set.projIcc (-K) K le (v x),
    ((LipschitzWith.projIcc le).continuous.comp v.continuous).subtypeVal⟩
  refine ⟨u, fun x => abs_le.mpr (Set.projIcc (-K) K le (v x)).property, lt_of_le_of_lt ?_ hv⟩
  rw [dist_eq_norm_sub, dist_eq_norm_sub]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [bound, Lp.coeFn_sub F (ContinuousMap.toLp p μ ℝ u),
    Lp.coeFn_sub F (ContinuousMap.toLp p μ ℝ v),
    ContinuousMap.coeFn_toLp (p := p) (𝕜 := ℝ) μ u,
    ContinuousMap.coeFn_toLp (p := p) (𝕜 := ℝ) μ v] with x hx h₁ h₂ hu hv
  rw [h₁, h₂, Pi.sub_apply, Pi.sub_apply, hu, hv]
  have d := (LipschitzWith.projIcc le).dist_le_mul (F x) (v x)
  rw [Set.projIcc_of_mem le (abs_le.mp hx), Subtype.dist_eq, NNReal.coe_one, one_mul,
    dist_eq_norm_sub, dist_eq_norm_sub] at d
  exact d

namespace ComplexCover
variable {ι κ : Type*} [Fintype ι] (a : ComplexCover ι κ X)
  (μ : Measure X) [IsProbabilityMeasure μ] {F : Lp ℝ p μ}

omit [CompactSpace X] [BorelSpace X] [IsProbabilityMeasure μ] in
private theorem rescale_centered_test {d : ℝ} (hK : 0 ≤ K) (hd : 0 < d)
    (g : a.Test4) (mean : (∫ x, g.val x ∂μ) = 0) (cap : ∀ x, |g.val x| ≤ K + d) :
    ∃ v : a.Test4, (∫ x, v.val x ∂μ) = 0 ∧ (∀ x, |v.val x| ≤ K) ∧
      ∀ x, |g.val x - v.val x| ≤ d := by
  let c := K / (K + d)
  have pos : 0 < K + d := add_pos_of_nonneg_of_pos hK hd
  have c0 : 0 ≤ c := div_nonneg hK pos.le
  have c1 : c ≤ 1 := (div_le_one pos).mpr (le_add_of_nonneg_right hd.le)
  have eq : c * (K + d) = K := div_mul_cancel₀ K pos.ne'
  refine ⟨c • g, ?_, fun x => ?_, fun x => ?_⟩
  · change (∫ x, c * g.val x ∂μ) = 0
    rw [integral_const_mul, mean, mul_zero]
  · change |c * g.val x| ≤ K
    rw [abs_mul, abs_of_nonneg c0]
    exact (mul_le_mul_of_nonneg_left (cap x) c0).trans_eq eq
  · change |g.val x - c * g.val x| ≤ d
    rw [← one_sub_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr c1)]
    refine (mul_le_mul_of_nonneg_left (cap x) (sub_nonneg.mpr c1)).trans_eq ?_
    rw [sub_mul, one_mul, eq, add_sub_cancel_left]

/-- Approximate in Lᵖ while preserving the zero mean and the essential bound. -/
theorem exists_centered_test4ToLp (hp : p ≠ ∞) (hK : 0 ≤ K)
    (mean : (∫ x, F x ∂μ) = 0) (bound : ∀ᵐ x ∂μ, |F x| ≤ K) (he : 0 < ε) :
    ∃ g : a.Test4, (∫ x, g.val x ∂μ) = 0 ∧ (∀ x, |g.val x| ≤ K) ∧
      dist F (a.test4ToLp μ p g) < ε := by
  have hδ : 0 < ε / 5 := by linarith
  obtain ⟨u, hu, near⟩ := exists_bounded_continuous_toLp hp hK bound hδ
  let m := ∫ x, u x ∂μ
  have small : |m| ≤ ε / 5 := by
    have h := (abs_integral_sub_le_dist_lp F (ContinuousMap.toLp p μ ℝ u)).trans near.le
    rwa [mean, zero_sub, abs_neg, integral_congr_ae (ContinuousMap.coeFn_toLp μ u)] at h
  have zero : (∫ x, u x - m ∂μ) = 0 := by
    rw [integral_sub (u.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (integrable_const _)]
    simp [m]
  obtain ⟨g, mg, close⟩ := a.approximate_centered μ (u.continuous.sub continuous_const) zero hδ
  let d := ε / 5 + ε / 5
  have hd : 0 < d := add_pos hδ hδ
  have diff (x : X) : |u x - g.val x| ≤ d := by
    rw [abs_sub_comm]
    refine (abs_sub_le _ (u x - m) _).trans (add_le_add (close x) ?_)
    simpa using small
  have cap (x : X) : |g.val x| ≤ K + d := by
    have h := abs_sub_abs_le_abs_sub (g.val x) (u x)
    rw [abs_sub_comm] at h
    linarith [hu x, diff x]
  obtain ⟨v, mv, cap', excess⟩ := a.rescale_centered_test μ hK hd g mg cap
  refine ⟨v, mv, cap', (dist_triangle F (ContinuousMap.toLp p μ ℝ u) _).trans_lt ?_⟩
  have err : dist (ContinuousMap.toLp p μ ℝ u) (a.test4ToLp μ p v) ≤ d + d := by
    rw [dist_eq_norm_sub]
    have h : ∀ᵐ x ∂μ, ‖(ContinuousMap.toLp p μ ℝ u - a.test4ToLp μ p v) x‖ ≤ d + d := by
      filter_upwards [Lp.coeFn_sub (ContinuousMap.toLp p μ ℝ u) (a.test4ToLp μ p v),
        ContinuousMap.coeFn_toLp (p := p) (𝕜 := ℝ) μ u,
        a.coeFn_test4ToLp μ p v] with x hx h₁ h₂
      rw [hx, Pi.sub_apply, h₁, h₂, Real.norm_eq_abs]
      exact (abs_sub_le _ (g.val x) _).trans (add_le_add (diff x) (excess x))
    simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound (add_nonneg hd.le hd.le) h
  dsimp [d] at err
  linarith

/-- Uniform pointwise control along a sequence converging strongly in Lᵖ.
The zero datum is handled without any division by K. -/
theorem approximate_centered_test4ToLp (hK : 0 ≤ K)
    (mean : (∫ x, F x ∂μ) = 0) (bound : ∀ᵐ x ∂μ, |F x| ≤ K) (hp : p ≠ ∞ := by simp) :
    ∃ g : ℕ → a.Test4, (∀ n, (∫ x, (g n).val x ∂μ) = 0) ∧
      (∀ n x, |(g n).val x| ≤ K) ∧ Tendsto (fun n => a.test4ToLp μ p (g n)) atTop (𝓝 F) := by
  let S := a.test4ToLp μ p '' {g : a.Test4 |
    (∫ x, g.val x ∂μ) = 0 ∧ ∀ x, |g.val x| ≤ K}
  have mem : F ∈ closure S := by
    refine Metric.mem_closure_iff.mpr fun δ hδ => ?_
    obtain ⟨g, mg, cap, near⟩ := a.exists_centered_test4ToLp μ hp hK mean bound hδ
    exact ⟨_, ⟨g, ⟨mg, cap⟩, rfl⟩, near⟩
  obtain ⟨u, hu, lim⟩ := mem_closure_iff_seq_limit.mp mem
  choose g hg eq using hu
  exact ⟨g, fun n => (hg n).1, fun n => (hg n).2, (funext eq).symm ▸ lim⟩

/-- To check a closed condition on mean-zero Lᵖ, it suffices to check
mean-zero fourth-order tests. No essential bound on the datum is needed. -/
theorem induction_on_centered_test4ToLp (hp : p ≠ ∞) {P : Lp ℝ p μ → Prop}
    (closed : IsClosed {u | P u})
    (test : ∀ g : a.Test4, (∫ x, g.val x ∂μ) = 0 → P (a.test4ToLp μ p g))
    (mean : (∫ x, F x ∂μ) = 0) : P F := by
  let m (v : Lp ℝ p μ) := ∫ x, v x ∂μ
  have lip : LipschitzWith 1 m := by
    refine lipschitzWith_iff_dist_le_mul.mpr fun v w => ?_
    rw [Real.dist_eq, NNReal.coe_one, one_mul]
    exact abs_integral_sub_le_dist_lp v w
  let proj (v : Lp ℝ p μ) := v - Lp.const p μ (m v)
  have cont : Continuous proj :=
    continuous_id.sub ((Lp.constL p μ ℝ).continuous.comp lip.continuous)
  have fixed : proj F = F := by simp [proj,m,mean]
  rw [← fixed]
  refine (a.denseRange_test4ToLp μ hp).induction_on (p := fun v => P (proj v))
    F (closed.preimage cont) fun g => ?_
  let c := m (a.test4ToLp μ p g)
  let h : a.Test4 := ⟨fun x => g.val x - c, fun i => (g.property i).sub contDiffOn_const⟩
  have z : (∫ x, h.val x ∂μ) = 0 := by
    change (∫ x, g.val x - c ∂μ) = 0
    rw [integral_sub ((a.continuous_test4 g).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (integrable_const _)]
    simp [c,m,integral_congr_ae (a.coeFn_test4ToLp μ p g)]
  have eq : proj (a.test4ToLp μ p g) = a.test4ToLp μ p h := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_sub (a.test4ToLp μ p g) (Lp.const p μ c),
      Lp.coeFn_const p μ c, a.coeFn_test4ToLp μ p g, a.coeFn_test4ToLp μ p h] with x hx hc hg hh
    rw [hh]
    change (a.test4ToLp μ p g - Lp.const p μ c) x = _
    rw [hx, Pi.sub_apply, hg, hc]
    rfl
  rw [eq]
  exact test _ z

end ComplexCover
end Kahler
