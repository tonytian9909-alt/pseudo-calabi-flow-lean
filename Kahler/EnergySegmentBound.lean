module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Ring

/-! # Convex energy drops and local approximation

For Tian–Zheng, arXiv:2612.44063v1, Claim 5.17, the two variations
give a nonincreasing convex energy. Only its initial right derivative
is used at the boundary. The approximation steps use convergence of
three pairings, each of which may be localized by the same cutoff.
-/
@[expose] public section
namespace Kahler.EnergySegment
open Set Filter MeasureTheory
open scoped Topology

/-- A sharp drop bound without any endpoint value of the second
derivative or continuity of the first derivative at either endpoint. -/
theorem bounds {G dG ddG : ℝ → ℝ} {D : ℝ}
    (cont : ContinuousOn G (Icc 0 1))
    (initial : HasDerivWithinAt G (-D) (Icc 0 1) 0)
    (first : ∀ t ∈ Ioo 0 1, HasDerivAt G (dG t) t)
    (second : ∀ t ∈ Ioo 0 1, HasDerivAt dG (ddG t) t)
    (dec : ∀ t ∈ Ioo 0 1, dG t ≤ 0)
    (curv : ∀ t ∈ Ioo 0 1, 0 ≤ ddG t) :
    0 ≤ G 0 - G 1 ∧ G 0 - G 1 ≤ D := by
  rw [← interior_Icc] at first second dec curv
  have d := fun t ht => (first t ht).hasDerivWithinAt (s := interior (Icc 0 1))
  have anti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) cont d dec
  have cv := convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _) cont d
    (fun t ht => (second t ht).hasDerivWithinAt) curv
  have left := left_mem_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)
  have right := right_mem_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)
  have secant := cv.le_slope_of_hasDerivWithinAt left right zero_lt_one initial
  rw [slope_def_field, sub_zero, div_one] at secant
  exact ⟨sub_nonneg.mpr (anti left right zero_le_one), by rwa [← neg_le_neg_iff, neg_sub]⟩

/-- With pairings A = ∫u dμᵤ, B = ∫v dμᵥ, C = ∫v dμᵤ, the drop is B − A
and its upper bound is K(C − A), with K = N + 1 in Claim 5.17.
The approximants need the estimate only eventually, so coincidence
near the boundary may hold only for sufficiently small smoothing radii. -/
theorem of_pairing_limits {ι : Type*} {l : Filter ι} [l.NeBot]
    {A B C : ι → ℝ} {a b c K : ℝ}
    (ha : Tendsto A l (𝓝 a)) (hb : Tendsto B l (𝓝 b)) (hc : Tendsto C l (𝓝 c))
    (drop : ∀ᶠ i in l, 0 ≤ B i - A i ∧ B i - A i ≤ K * (C i - A i)) :
    0 ≤ b - a ∧ b - a ≤ K * (c - a) :=
  ⟨ge_of_tendsto (hb.sub ha) (drop.mono fun _ h => h.1),
    le_of_tendsto_of_tendsto (hb.sub ha) ((hc.sub ha).const_mul K) (drop.mono fun _ h => h.2)⟩

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- Measures agree on the core U. Charging the change there and the
old tail together costs ε times the old mass, even for a moving core.
The remaining term uses only the new mass outside U. -/
theorem integral_error_of_locality {ν : Measure X} [IsFiniteMeasure ν]
    {g h : X → ℝ} {U : Set X} {ε δ : ℝ}
    (ig : Integrable g μ) (ih : Integrable h ν) (meas : MeasurableSet U)
    (same : ν.restrict U = μ.restrict U)
    (close : ∀ x ∈ U, |h x - g x| ≤ ε)
    (tail : ∀ x ∉ U, |g x| ≤ ε) (tail' : ∀ x ∉ U, |h x| ≤ δ) :
    |(∫ x, h x ∂ν) - ∫ x, g x ∂μ| ≤ ε * μ.real univ + δ * ν.real Uᶜ := by
  have core : Integrable (U.indicator h) μ := by
    rw [integrable_indicator_iff meas, IntegrableOn, ← same]
    exact ih.integrableOn
  have err : |(∫ x in U, h x ∂ν) - ∫ x, g x ∂μ| ≤ ε * μ.real univ := by
    rw [same, ← integral_indicator meas, ← integral_sub core ig, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le_const (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs]
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx]
      exact close x hx
    · rw [indicator_of_notMem hx, zero_sub, abs_neg]
      exact tail x hx
  rw [← integral_add_compl meas ih, add_sub_right_comm]
  refine (abs_add_le _ _).trans (add_le_add err ?_)
  rw [← Real.norm_eq_abs]
  exact norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _)
    fun x hx => by rw [Real.norm_eq_abs]; exact tail' x hx

/-- The final truncation step in Claim 5.17. For each sufficiently small
parameter, the potential shifts by ε and the measure stays fixed on U.
The two tail bounds and the common mass bound give an error of at most
3 ε M. No convergence of the measures away from U is needed. -/
theorem tendsto_truncated_integral {ι : Type*} {l : Filter ι}
    {ν : ι → Measure X} {g : X → ℝ} {h : ι → X → ℝ} {ε : ι → ℝ} {M : ℝ}
    (small : Tendsto ε l (𝓝 0)) (ig : Integrable g μ) (mass : μ.real univ ≤ M)
    (approx : ∀ᶠ i in l, 0 ≤ ε i ∧ IsFiniteMeasure (ν i) ∧ (ν i).real univ ≤ M ∧
      Integrable (h i) (ν i) ∧ ∃ U : Set X, MeasurableSet U ∧
        (ν i).restrict U = μ.restrict U ∧ EqOn (h i) (fun x => g x - ε i) U ∧
        (∀ x ∉ U, |g x| ≤ ε i) ∧ ∀ x ∉ U, |h i x| ≤ 2 * ε i) :
    Tendsto (fun i => ∫ x, h i x ∂ν i) l (𝓝 (∫ x, g x ∂μ)) := by
  have vanish : Tendsto (fun i => 3 * ε i * M) l (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using (small.const_mul 3).mul_const M
  refine tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ vanish)
  filter_upwards [approx] with i hi
  obtain ⟨he,fin,cap,ih,U,meas,same,shift,tail,tail'⟩ := hi
  rw [Real.dist_eq]
  refine (integral_error_of_locality ig ih meas same ?_ tail tail').trans ?_
  · intro x hx
    rw [shift hx, sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_nonneg he]
  · have outside := (measureReal_mono (μ := ν i) (subset_univ Uᶜ)).trans cap
    exact (add_le_add (mul_le_mul_of_nonneg_left mass he)
      (mul_le_mul_of_nonneg_left outside (mul_nonneg zero_le_two he))).trans_eq (by ring)

end Kahler.EnergySegment
