module

public import Kahler.MongeAmpere.W3Density
import Kahler.ProductGeometry.ProductVolume
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Sobolev norm conventions for the Chen–He estimate

Take the q-th root once, after summing the moments of all orders.
The comparison with the sum of norms is uniform in the background
and the function. In particular the cost at order three is fixed
before choosing a density or a solution.
-/
@[expose] public section
noncomputable section
namespace Kahler

/-- Compare the root of a sum of nonnegative moments with the sum of their
roots. The lower bound is sharp on a single nonzero entry, the upper bound
on constant entries. -/
theorem sum_root_bounds {ι : Type*} (s : Finset ι) {m : ι → ℝ}
    (nn : ∀ i ∈ s, 0 ≤ m i) {q : ℝ} (hq : 1 ≤ q) :
    (∑ i ∈ s, m i) ^ q⁻¹ ≤ ∑ i ∈ s, m i ^ q⁻¹ ∧
    (∑ i ∈ s, m i ^ q⁻¹) ≤ (s.card : ℝ) ^ (1 - q⁻¹) * (∑ i ∈ s, m i) ^ q⁻¹ := by
  have pos := zero_lt_one.trans_le hq
  refine ⟨Real.rpow_sum_le_sum_rpow s nn (inv_pos.mpr pos) (inv_le_one_of_one_le₀ hq), ?_⟩
  have abs (i) (hi : i ∈ s) : |m i ^ q⁻¹| = m i ^ q⁻¹ :=
    abs_of_nonneg (Real.rpow_nonneg (nn i hi) _)
  have est := Real.rpow_sum_le_const_mul_sum_rpow s (fun i => m i ^ q⁻¹) hq
  rw [Finset.sum_congr rfl abs, Finset.sum_congr rfl
    (show ∀ i ∈ s, |m i ^ q⁻¹| ^ q = m i from fun i hi => by
      rw [abs i hi, Real.rpow_inv_rpow (nn i hi) pos.ne'])] at est
  have card : 0 ≤ (s.card : ℝ) := by positivity
  have hs : 0 ≤ ∑ i ∈ s, m i ^ q⁻¹ :=
    Finset.sum_nonneg fun i hi => Real.rpow_nonneg (nn i hi) _
  have h := Real.rpow_le_rpow (Real.rpow_nonneg hs q) est (inv_pos.mpr pos).le
  rwa [Real.rpow_rpow_inv hs pos.ne', Real.mul_rpow (Real.rpow_nonneg card _)
    (Finset.sum_nonneg nn), ← Real.rpow_mul card, sub_mul, mul_inv_cancel₀ pos.ne',
    one_mul] at h

namespace ComplexCover.Potential
open MeasureTheory Set

section Sobolev
variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  {a : ComplexCover ι κ X} (b : a.Potential)

/-- The single-root Sobolev norm in the background Riemannian volume. -/
def covariantSobolevPower (k : ℕ) (q : ℝ) (φ : X → ℝ) : ℝ :=
  (∑ j ∈ Finset.range (k+1), moment b.riemannianVolume q (b.scalarJetNorm φ j)) ^ q⁻¹

theorem covariantSobolevPower_bounds (k : ℕ) {q : ℝ} (hq : 1 ≤ q) (φ : X → ℝ) :
    b.covariantSobolevPower k q φ ≤ b.covariantSobolev k q φ ∧
      b.covariantSobolev k q φ ≤ ((k+1 : ℕ) : ℝ) ^ (1 - q⁻¹) *
        b.covariantSobolevPower k q φ := by
  simpa only [covariantSobolevPower, covariantSobolev, Finset.card_range] using
    sum_root_bounds (Finset.range (k+1)) (m := fun j =>
      moment b.riemannianVolume q (b.scalarJetNorm φ j))
      (fun _ _ => moment_nonneg _ _ (b.scalarJetNorm_nonneg _ _)) hq

theorem covariantSobolevPower_eq_integral [CompactSpace X] (hb : b.Smooth)
    {φ : X → ℝ} (hf : a.SmoothScalar φ) (k : ℕ) {q : ℝ} (hq : 0 ≤ q) :
    b.covariantSobolevPower k q φ =
      (∫ x, b.jetDensity k q φ x ∂b.riemannianVolume) ^ q⁻¹ := by
  let := b.riemannianVolume_finite
  unfold jetDensity
  rw [integral_finsetSum]
  · rfl
  · exact fun j _ => integrable_pow (continuous_scalarJetNorm hb hf j) hq

end Sobolev

variable {X κ : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [Fintype κ]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {b : a.Potential} {q : ℝ}

/-- Chen–He, arXiv:1004.0543v2, (4.2), in complex dimension at least two.
Use the constant sequence for a smooth density already attained by a
normalized smooth solution. Both norms take a single q-th root. -/
def ChenHePower (b : a.Potential) (q : ℝ) : Prop :=
  CompactSpace X → ConnectedSpace X → b.Smooth → 2 ≤ n → 2 * (n : ℝ) < q →
    ∀ K : ℝ, 0 < K → ∃ L : ℝ, 0 ≤ L ∧ ∀ F, a.SmoothScalar F →
      (∫ x, Real.exp (F x) ∂b.riemannianVolume) = b.riemannianVolume.real univ →
      b.covariantSobolevPower 1 q F ≤ K → (∃ φ, b.NormalizedDensitySolution F φ) →
        ∃ ψ, b.NormalizedDensitySolution F ψ ∧ b.covariantSobolevPower 3 q ψ ≤ L

/-- The input threshold is unchanged. At order three the four terms
cost a factor of 4^(1−1/q), independent of the selected solution. -/
theorem ChenHePower.density (ref : b.ChenHePower q) (hn : 2 ≤ n) :
    b.ChenHeDensity q := by
  intro compact conn hb _ hq K hk
  have dim : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have one : 1 ≤ q := by linarith
  obtain ⟨L,nn,choose⟩ := ref compact conn hb hn hq K hk
  refine ⟨((3+1 : ℕ) : ℝ) ^ (1 - q⁻¹) * L, by positivity, fun F sm mass size sol => ?_⟩
  obtain ⟨ψ,ok,cap⟩ := choose F sm mass
    ((b.covariantSobolevPower_bounds 1 one F).1.trans size) sol
  exact ⟨ψ,ok,(b.covariantSobolevPower_bounds 3 one ψ).2.trans
    (mul_le_mul_of_nonneg_left cap (by positivity))⟩

/-- In the opposite direction only the threshold on the log density
changes, by the order-one factor 2^(1−1/q). -/
theorem ChenHeDensity.power (ref : b.ChenHeDensity q) : b.ChenHePower q := by
  intro compact conn hb hn hq K hk
  have dim : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have one : 1 ≤ q := by linarith
  obtain ⟨L,nn,choose⟩ := ref compact conn hb (by omega) hq
    (((1+1 : ℕ) : ℝ) ^ (1 - q⁻¹) * K) (by positivity)
  refine ⟨L,nn,fun F sm mass size sol => ?_⟩
  obtain ⟨ψ,ok,cap⟩ := choose F sm mass
    ((b.covariantSobolevPower_bounds 1 one F).2.trans
      (mul_le_mul_of_nonneg_left size (by positivity))) sol
  exact ⟨ψ,ok,(b.covariantSobolevPower_bounds 3 one ψ).1.trans cap⟩

theorem chenHePower_iff_density (hn : 2 ≤ n) : b.ChenHePower q ↔ b.ChenHeDensity q :=
  ⟨fun h => h.density hn, ChenHeDensity.power⟩

end ComplexCover.Potential
end Kahler
