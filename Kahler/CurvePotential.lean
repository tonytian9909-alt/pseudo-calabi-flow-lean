module

public import Kahler.CurveDensity
public import Kahler.PoissonSchauder
public import Kahler.PotentialEstimate
public import Kahler.Sobolev.SobolevExponential

/-! # Control of potentials by the log density on a compact Kähler curve

Use the scalar Poisson equation at the full Morrey exponent. The elliptic
constant is fixed first, then the Sobolev budget, then the metric and
its potential. There is no dependence on a flow or on time.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MeasureTheory

variable {X κ : Type*} [MetricSpace X] [CompactSpace X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] [Nonempty X] {n : ℕ}
  {a : ComplexCover (Fin n) κ X} {b : a.Potential}
  (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure] {q : ℝ}
  (lip : ∀ i, ChartBiLip (a.e i))

include lip in
/-- One budget for the value and the Hölder seminorm, in any additive gauge. -/
theorem curve_laplacian_bound (b : a.Potential) (one : n = 1)
    (hq : 2 * (n : ℝ) < q) (C : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ v ψ, b.Represents v ψ →
      sobolev (b.volume ν) q (b.ratio v) (b.length (b.ratio v)) ≤ C →
      (∀ x, |b.laplacian ψ x| ≤ K) ∧
      ∀ x y, |b.laplacian ψ x - b.laplacian ψ y| ≤ K * dist x y ^ (1 - 2 * (n : ℝ) / q) := by
  have hn : 0 < n := by rw [one]; exact Nat.zero_lt_one
  obtain ⟨K,hK,cap⟩ := b.sobolev_exp_sub_one ν lip hn hq (le_max_right C 0)
  refine ⟨K,hK,fun v ψ rep h => ?_⟩
  simp_rw [rep.curve_laplacian (by simpa using one)]
  exact cap _ (b.smooth_ratio v) (h.trans (le_max_left _ _))

/-- A mean-zero elliptic estimate gives the energy-normalized estimate with
constant twice the product of the elliptic and density bounds. -/
theorem PoissonSchauder.curve {w : a.Partition} (one : n = 1)
    (hq : 2 * (n : ℝ) < q) (est : b.PoissonSchauder ν (1 - 2 * (n : ℝ) / q) lip w) :
    b.PotentialEstimate ν q (1 - 2 * (n : ℝ) / q) lip w := by
  have hn : 0 < n := by rw [one]; exact Nat.zero_lt_one
  have hq' := lt_trans (mul_pos zero_lt_two (Nat.cast_pos.mpr hn)) hq
  have pos := sub_pos.mpr ((div_lt_one hq').mpr hq)
  obtain ⟨L,hL,lap⟩ := est
  intro C
  obtain ⟨K,hK,cap⟩ := b.curve_laplacian_bound ν lip one hq C
  refine ⟨_,mul_nonneg zero_le_two (mul_nonneg hL hK.le),
    energy_bound_of_mean ν lip w pos (morrey_lt_one hn hq le_rfl) ?_⟩
  intro v ψ rep _ zero h hf
  obtain ⟨size,diff⟩ := cap v ψ rep h
  exact lap ψ hf zero K hK.le size diff

end Kahler.ComplexCover.Potential
