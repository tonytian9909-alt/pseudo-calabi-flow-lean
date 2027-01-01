module

public import Kahler.Pluripotential.ContinuousWedgeProduct
public import Kahler.Pluripotential.PSHTruncation

/-! # Non-pluripolar products of continuous potentials

Di Nezza–Trapani, §2, formula (4), diagonal case. Restrict each
truncated Bedford–Taylor product to the *strict* superlevel set before
taking the weak limit. On the compact continuous locus the restricted
measures themselves are eventually constant.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MeasureTheory Filter Set
open scoped Topology ENNReal

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace M]
  [MeasurableSpace M] [BorelSpace M] {a : ComplexCover ι κ M} {b : a.Potential}
  {u : M → ℝ} {μ η : Measure M}

structure IsNonPluripolar (b : a.Potential) (u : M → ℝ) (μ : Measure M) : Prop where
  positive : b.PositiveCurrent u
  finite : IsFiniteMeasure μ
  truncations : ∃ σ : ℕ → Measure M, (∀ k, b.IsBedfordTaylor (b.truncated u k) (σ k)) ∧
    ∀ g : C(M, ℝ), Tendsto (fun k => ∫ x in b.aboveLevel u k, g x ∂σ k)
      atTop (𝓝 (∫ x, g x ∂μ))

omit [BorelSpace M] in
theorem IsNonPluripolar.psh (h : b.IsNonPluripolar u μ) : b.ContinuousPSH u :=
  h.positive.psh

variable [CompactSpace M]

theorem IsBedfordTaylor.truncations_eq (h : b.IsBedfordTaylor u μ)
    {σ : ℕ → Measure M} (seq : ∀ k, b.IsBedfordTaylor (b.truncated u k) (σ k)) :
    ∀ᶠ k in atTop, (σ k).restrict (b.aboveLevel u k) = μ := by
  filter_upwards [h.psh.eventually_truncated] with k hk
  have hσ := seq k
  rw [hk.1] at hσ
  rw [hk.2, Measure.restrict_univ, hσ.unique h]

theorem IsBedfordTaylor.nonPluripolar (h : b.IsBedfordTaylor u μ)
    {σ : ℕ → Measure M} (seq : ∀ k, b.IsBedfordTaylor (b.truncated u k) (σ k)) :
    b.IsNonPluripolar u μ := by
  refine ⟨h.positive,h.finite,σ,seq,fun g => tendsto_const_nhds.congr' ?_⟩
  filter_upwards [h.truncations_eq seq] with k hk
  exact congrArg (fun m => ∫ x, g x ∂m) hk.symm

theorem IsNonPluripolar.bedfordTaylor (h : b.IsNonPluripolar u μ) : b.IsBedfordTaylor u μ := by
  obtain ⟨σ,seq,lim⟩ := h.truncations
  obtain ⟨k,hk,_⟩ := h.psh.eventually_truncated.exists
  have hk' := seq k
  rw [hk] at hk'
  let := h.finite
  let := hk'.finite
  have e : μ = σ k := by
    apply measure_eq_of_integral_continuous
    intro g
    apply tendsto_nhds_unique (lim g)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hk'.truncations_eq seq] with j hj
    exact congrArg (fun m => ∫ x, g x ∂m) hj.symm
  exact e.symm ▸ hk'

theorem IsNonPluripolar.unique (h : b.IsNonPluripolar u μ)
    (k : b.IsNonPluripolar u η) : μ = η :=
  h.bedfordTaylor.unique k.bedfordTaylor

variable [Fintype κ] {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure] {c : ℝ≥0∞}

theorem AffineMA.nonPluripolar (solve : b.AffineMA) (hb : b.Smooth)
    (hu : b.ContinuousPSH u) (fin : c ≠ ∞)
    (scale : ∀ v : a.Potential, a.wedgeMeasure v.metric univ = c • v.volume ν) :
    b.IsNonPluripolar u (c • a.mongeAmpere ν b.metric u) :=
  (solve.bedfordTaylor hb hu fin scale).nonPluripolar
    (fun k => solve.bedfordTaylor hb (hu.truncated k) fin scale)

end Kahler.ComplexCover.Potential
