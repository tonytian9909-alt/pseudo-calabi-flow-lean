module

public import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Tactic.Linarith

/-! # One weak limit for a family of approximations

Compactness of probability measures supplies one cluster point for a
single reference sequence. A two-index estimate on dense tests then
identifies the limit of every sequence, without uniformity in the
choice of approximations. Probability normalization makes passage to
arbitrary continuous tests uniform in both indices.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Filter Topology

variable {X I : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
  [BorelSpace X] {S : Set C(X, ℝ)}

private theorem probabilityIntegral_dist (μ : Measure X) [IsProbabilityMeasure μ]
    (f g : C(X, ℝ)) :
    dist (∫ x, f x ∂μ) (∫ x, g x ∂μ) ≤ dist f g := by
  rw [dist_eq_norm,dist_eq_norm,← integral_sub (f.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) (g.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
  exact (norm_integral_le_of_norm_le_const (μ := μ)
    (ae_of_all _ (f-g).norm_coe_le_norm)).trans (by rw [probReal_univ,mul_one])

/-- A dense subset suffices to test convergence of probability measures.
The approximating functions may depend on the test and the tolerance. -/
theorem tendstoProbabilityOfDense {m : ℕ → Measure X} {μ : Measure X}
    [IsProbabilityMeasure μ] (prob : ∀ k, IsProbabilityMeasure (m k))
    (dense : Dense S) (tests : ∀ ξ ∈ S,
      Tendsto (fun k => ∫ x, ξ x ∂m k) atTop (𝓝 (∫ x, ξ x ∂μ))) (f : C(X, ℝ)) :
    Tendsto (fun k => ∫ x, f x ∂m k) atTop (𝓝 (∫ x, f x ∂μ)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have third : 0 < ε/3 := by positivity
  obtain ⟨g,hg,close⟩ := dense.exists_dist_lt f third
  filter_upwards [Metric.tendsto_nhds.mp (tests g hg) _ third] with k hk
  have : IsProbabilityMeasure (m k) := prob k
  have a := (probabilityIntegral_dist (m k) f g).trans_lt close
  have b := (probabilityIntegral_dist μ g f).trans_lt ((dist_comm g f).trans_lt close)
  refine (dist_triangle _ (∫ x, g x ∂m k) _).trans_lt ?_
  linarith only [a,b,hk,dist_triangle (∫ x, g x ∂m k) (∫ x, g x ∂μ) (∫ x, f x ∂μ)]

/-- Existence of a common weak limit. The tail index may depend on
the pair of approximations, the dense test, and the tolerance. -/
theorem weakProbabilityLimit [Nonempty I] (m : I → ℕ → Measure X)
    (prob : ∀ i k, IsProbabilityMeasure (m i k)) (dense : Dense S)
    (cross : ∀ ξ ∈ S, ∀ i j : I, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ k ≥ N, ∀ l ≥ N,
      |(∫ x, ξ x ∂m i k) - ∫ x, ξ x ∂m j l| ≤ ε) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ ∀ (i : I) (ξ : C(X, ℝ)),
      Tendsto (fun k => ∫ x, ξ x ∂m i k) atTop (𝓝 (∫ x, ξ x ∂μ)) := by
  obtain ⟨j⟩ := ‹Nonempty I›
  let ref : ℕ → ProbabilityMeasure X := fun k => ⟨m j k,prob j k⟩
  obtain ⟨μ,acc⟩ := exists_clusterPt_of_compactSpace (map ref atTop)
  refine ⟨μ,μ.property,fun i => tendstoProbabilityOfDense (prob i) dense ?_⟩
  intro ξ hξ
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨N,hN⟩ := cross ξ hξ i j (ε/2) (half_pos he)
  have close : ∀ᶠ ν : ProbabilityMeasure X in 𝓝 μ,
      dist (∫ x, ξ x ∂ν) (∫ x, ξ x ∂μ) < ε/2 :=
    Metric.tendsto_nhds.mp (ProbabilityMeasure.continuous_integral_of_compactSpace ξ).continuousAt
      _ (half_pos he)
  obtain ⟨l,hl,large⟩ := ((frequently_map.mp (acc.frequently close)).and_eventually
    (eventually_ge_atTop N)).exists
  filter_upwards [eventually_ge_atTop N] with k hk
  have bound : dist (∫ x, ξ x ∂m i k) (∫ x, ξ x ∂ref l) ≤ ε/2 :=
    (Real.dist_eq _ _).trans_le (hN k hk l large)
  exact (dist_triangle _ (∫ x, ξ x ∂ref l) _).trans_lt
    ((add_lt_add_of_le_of_lt bound hl).trans_eq (add_halves ε))

end Kahler
