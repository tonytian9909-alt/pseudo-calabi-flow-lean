module

public import Kahler.VolumeCauchy
public import Kahler.WeakVolumeLimit
public import Kahler.CoverPartition

/-! # Extending Kähler volumes by uniform approximation of potentials

First construct a finite measure as a weak limit along one sequence.
The test estimates identify all such limits and give convergence along
every other approximation. Equal mass follows from the smooth class.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MeasureTheory Filter Set
open scoped Topology

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [MetricSpace M]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M] {a : ComplexCover ι κ M}
  (b : a.Potential) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
  {u : ℕ → a.Potential} {φ : ℕ → M → ℝ} {f : M → ℝ} {μ η : Measure M}

/-- A convergent approximating sequence is required. The individual
representatives need only be C⁴. -/
structure IsMALimit (f : M → ℝ) (μ : Measure M) : Prop where
  finite : IsFiniteMeasure μ
  witness : ∃ (v : ℕ → a.Potential) (ψ : ℕ → M → ℝ),
    (∀ n, b.Represents (v n) (ψ n)) ∧ TendstoUniformly ψ f atTop ∧
      ∀ g : C(M, ℝ), Tendsto (fun n => ∫ x, g x ∂(v n).volume ν) atTop (𝓝 (∫ x, g x ∂μ))

theorem exists_ma_limit (rep : ∀ n, b.Represents (u n) (φ n))
    (lim : TendstoUniformly φ f atTop) :
    ∃ μ, b.IsMALimit ν f μ ∧ μ.real univ = (b.volume ν).real univ := by
  obtain ⟨μ,⟨fin,mass,weak⟩,_⟩ := existsUnique_weak_volume_limit (fun n => (u n).volume ν)
    (M := (b.volume ν).real univ) measureReal_nonneg (fun n => (u n).volume_finite ν)
    (fun n => ((rep n).mass_real a.cutoffs ν).symm) (b.volume_cauchy a.cutoffs ν rep lim)
  exact ⟨μ,⟨fin,u,φ,rep,lim,weak⟩,mass⟩

variable {b ν}

theorem IsMALimit.unique (h : b.IsMALimit ν f μ) (k : b.IsMALimit ν f η) : μ = η := by
  let := h.finite
  let := k.finite
  obtain ⟨u,φ,rep,lim,s⟩ := h.witness
  obtain ⟨v,ψ,rep',lim',s'⟩ := k.witness
  exact measure_eq_of_integral_continuous fun g =>
    b.volume_same_limit a.cutoffs ν rep lim rep' lim' g (s g) (s' g)

theorem IsMALimit.mass (h : b.IsMALimit ν f μ) : μ univ = b.volume ν univ := by
  let := h.finite
  let := b.volume_finite ν
  obtain ⟨u,φ,rep,lim,_⟩ := h.witness
  obtain ⟨η,k,m⟩ := b.exists_ma_limit ν rep lim
  apply (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [h.unique k,m]

theorem IsMALimit.tendsto (h : b.IsMALimit ν f μ)
    (rep : ∀ n, b.Represents (u n) (φ n)) (lim : TendstoUniformly φ f atTop)
    (g : C(M,ℝ)) :
    Tendsto (fun n => ∫ x, g x ∂(u n).volume ν) atTop (𝓝 (∫ x, g x ∂μ)) := by
  obtain ⟨L,hL⟩ := cauchySeq_tendsto_of_complete (b.volume_cauchy a.cutoffs ν rep lim g)
  obtain ⟨v,ψ,rep',lim',weak⟩ := h.witness
  rwa [b.volume_same_limit a.cutoffs ν rep lim rep' lim' g hL (weak g)] at hL

theorem Represents.isMALimit (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
    {v : a.Potential} (h : b.Represents v f) : b.IsMALimit ν f (v.volume ν) :=
  ⟨v.volume_finite ν,fun _ => v,fun _ => f,fun _ => h,
    Metric.tendstoUniformly_iff.mpr (fun _ he => Eventually.of_forall
      fun _ _ => by simpa using he),fun _ => tendsto_const_nhds⟩

end Kahler.ComplexCover.Potential
