module

public import Kahler.VolumeStability
public import Kahler.TestDensity
import Mathlib.Tactic.Linarith

/-! # Continuous tests and limits of Kähler volumes

Approximate the test once on the background cover. Equal total mass
controls the error in both endpoint integrals, independently of all
derivatives of the two potentials. For two approximations to the same
limit the resulting estimate holds at independent indices.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MeasureTheory Set Filter
open scoped Topology

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {a : ComplexCover ι κ M} (b : a.Potential) (w : a.Partition)
  (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

include w

/-- The modulus for a fixed continuous test is uniform over the entire
Kähler class. -/
theorem volume_uniformity (g : C(M, ℝ)) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {u v : a.Potential} {φ ψ : M → ℝ},
      b.Represents u φ → b.Represents v ψ → (∀ x, |φ x - ψ x| ≤ δ) →
      |(∫ x, g x ∂u.volume ν) - (∫ x, g x ∂v.volume ν)| < ε := by
  have pos : 0 < ε / 3 := by linarith
  obtain ⟨η,hη,small⟩ := exists_pos_mul_lt pos ((b.volume ν).real univ)
  obtain ⟨z,near⟩ := a.approximate_test4 g.continuous hη
  have error {k : a.Potential} {f : M → ℝ} (rep : b.Represents k f) :
      |(∫ x, z.val x ∂k.volume ν) - (∫ x, g x ∂k.volume ν)| < ε / 3 := by
    let := k.volume_finite ν
    have int {p : M → ℝ} (hp : Continuous p) : Integrable p (k.volume ν) :=
      hp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [← integral_sub (int (a.continuous_test4 z)) (int g.continuous), ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := η)
      (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (near x))).trans_lt ?_
    rw [← rep.mass_real w ν, mul_comm]
    exact small
  obtain ⟨C,_,bound⟩ := b.volume_stability w ν z
  obtain ⟨δ,hδ,lt⟩ := exists_pos_mul_lt pos C
  refine ⟨δ,hδ,?_⟩
  intro u v φ ψ hu hv h
  have mid := (bound hu hv hδ.le h).trans_lt lt
  have first := error hu
  rw [abs_sub_comm] at first
  refine (abs_sub_le _ (∫ x, z.val x ∂u.volume ν) _).trans_lt ?_
  have last := (abs_sub_le (∫ x, z.val x ∂u.volume ν) (∫ x, z.val x ∂v.volume ν)
    (∫ x, g x ∂v.volume ν)).trans_lt (add_lt_add mid (error hv))
  linarith only [first,last]

variable {u v : ℕ → a.Potential} {φ ψ : ℕ → M → ℝ} {f : M → ℝ}

/-- The two sequences may have different representatives, gauges and
rates of convergence. Only their common uniform limit is used. -/
theorem volume_mixed_cauchy
    (rep : ∀ n, b.Represents (u n) (φ n)) (tend : TendstoUniformly φ f atTop)
    (rep' : ∀ n, b.Represents (v n) (ψ n)) (tend' : TendstoUniformly ψ f atTop)
    (g : C(M, ℝ)) {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      dist (∫ x, g x ∂(u m).volume ν) (∫ x, g x ∂(v n).volume ν) < ε := by
  obtain ⟨δ,hδ,close⟩ := b.volume_uniformity w ν g he
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((Metric.tendstoUniformly_iff.mp tend _ (half_pos hδ)).and
    (Metric.tendstoUniformly_iff.mp tend' _ (half_pos hδ)))
  refine ⟨N,fun m hm n hn => ?_⟩
  rw [Real.dist_eq]
  apply close (rep m) (rep' n)
  intro x
  rw [← Real.dist_eq]
  exact (dist_triangle_right _ _ (f x)).trans
    ((add_le_add (by rw [dist_comm]; exact ((hN m hm).1 x).le)
      (by rw [dist_comm]; exact ((hN n hn).2 x).le)).trans_eq (add_halves δ))

theorem volume_cauchy (rep : ∀ n, b.Represents (u n) (φ n)) (tend : TendstoUniformly φ f atTop)
    (g : C(M, ℝ)) : CauchySeq (fun n => ∫ x, g x ∂(u n).volume ν) :=
  Metric.cauchySeq_iff.mpr fun _ he => b.volume_mixed_cauchy w ν rep tend rep tend g he

theorem volume_same_limit
    (rep : ∀ n, b.Represents (u n) (φ n)) (tend : TendstoUniformly φ f atTop)
    (rep' : ∀ n, b.Represents (v n) (ψ n)) (tend' : TendstoUniformly ψ f atTop)
    (g : C(M, ℝ)) {L L' : ℝ}
    (hL : Tendsto (fun n => ∫ x, g x ∂(u n).volume ν) atTop (𝓝 L))
    (hL' : Tendsto (fun n => ∫ x, g x ∂(v n).volume ν) atTop (𝓝 L')) :
    L = L' := by
  apply dist_eq_zero.mp
  refine tendsto_nhds_unique (hL.dist hL') (Metric.tendsto_nhds.mpr fun ε he => ?_)
  obtain ⟨N,hN⟩ := b.volume_mixed_cauchy w ν rep tend rep' tend' g he
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg]
  exact hN n hn n hn

end Kahler.ComplexCover.Potential
