module

public import Mathlib.MeasureTheory.Measure.Prokhorov

/-! # Weak limits of finite measures of fixed mass

Compactness gives one cluster point of the measures. Each scalar
integral is Cauchy, so it converges along the original sequence to its
value at that cluster point. No positive lower bound on the mass or
choice of normalization is required.
-/
@[expose] public section
namespace Kahler
open Filter MeasureTheory Set
open scoped Topology NNReal

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Equality on continuous real tests suffices for finite Borel measures. -/
theorem measure_eq_of_integral_continuous {μ ν : Measure X} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (eq : ∀ g : C(X,ℝ), (∫ x, g x ∂μ) = ∫ x, g x ∂ν) : μ = ν :=
  ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => eq ⟨g,g.continuous⟩

/-- A fixed-mass sequence has a unique weak limit when all continuous
real test integrals are Cauchy. This also covers mass zero. -/
theorem existsUnique_weak_volume_limit [CompactSpace X] (μ : ℕ → Measure X)
    {M : ℝ} (hM : 0 ≤ M) (hf : ∀ n, IsFiniteMeasure (μ n))
    (mass : ∀ n, (μ n).real univ = M)
    (hc : ∀ g : C(X,ℝ), CauchySeq (fun n => ∫ x, g x ∂μ n)) :
    ∃! m : Measure X, IsFiniteMeasure m ∧ m.real univ = M ∧
      ∀ g : C(X,ℝ), Tendsto (fun n => ∫ x, g x ∂μ n) atTop (𝓝 (∫ x, g x ∂m)) := by
  let F (n : ℕ) : FiniteMeasure X := ⟨μ n,hf n⟩
  let c : ℝ≥0 := ⟨M,hM⟩
  have k := isCompact_setOfPred_finiteMeasure_eq_of_compactSpace X c
  have mem : ∀ᶠ n in atTop, (F n).mass = c :=
    Eventually.of_forall fun n => NNReal.eq (mass n)
  obtain ⟨m,hm,lim⟩ := k.exists_mapClusterPt_of_frequently (f := F) mem.frequently
  have test (g : C(X,ℝ)) : Tendsto (fun n => ∫ x, g x ∂μ n) atTop
      (𝓝 (∫ x, g x ∂(m : Measure X))) := by
    have cont := FiniteMeasure.continuous_integral_of_compactSpace g
    exact le_nhds_of_cauchy_adhp (hc g) (lim.tendsto_comp (cont.tendsto m)).clusterPt
  refine ⟨m,⟨inferInstance,congrArg (fun r : ℝ≥0 => (r : ℝ)) hm,test⟩,?_⟩
  rintro ν ⟨hν,_,h⟩
  exact measure_eq_of_integral_continuous fun g => tendsto_nhds_unique (h g) (test g)

end Kahler
