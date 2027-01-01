module

public import Kahler.ChartWedgeMeasure
public import Kahler.Pluripotential.DecreasingPotential
public import Kahler.LeviCover

/-! # The decreasing approximation description of a continuous Monge–Ampère product

We use the full top power, with no factorial or mass normalization. On a
compact Kähler background, a continuous potential admits a decreasing
approximation by smooth strictly positive representatives. Dini's theorem
reduces independence of the approximation to uniform volume stability.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open Set Filter MeasureTheory
open scoped Topology ENNReal

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace M]
  [MeasurableSpace M] [BorelSpace M] {a : ComplexCover ι κ M} {b : a.Potential}
  {u : M → ℝ} {μ η : Measure M}

/-- Smooth Kähler representatives with scalar potentials decreasing to u. -/
structure DecreasesTo (b : a.Potential) (u : M → ℝ) (v : ℕ → a.Potential)
    (ψ : ℕ → M → ℝ) : Prop where
  represents : ∀ n, b.Represents (v n) (ψ n)
  smooth : ∀ n, (v n).Smooth
  antitone : Antitone ψ
  pointwise : ∀ x, Tendsto (fun n => ψ n x) atTop (𝓝 (u x))

/-- The continuous case of the Bedford–Taylor product, characterized
by convergence from above. Existence of an approximation is part of the
predicate, so the universal testing condition alone never suffices. -/
structure IsDecreasingProduct (b : a.Potential) (u : M → ℝ) (μ : Measure M) : Prop where
  positive : b.PositiveCurrent u
  finite : IsFiniteMeasure μ
  approximable : ∃ v ψ, b.DecreasesTo u v ψ
  weak : ∀ {v ψ}, b.DecreasesTo u v ψ → ∀ g : C(M,ℝ),
    Tendsto (fun n => ∫ x, g x ∂a.wedgeMeasure (v n).metric univ)
      atTop (𝓝 (∫ x, g x ∂μ))

omit [BorelSpace M] in
theorem IsDecreasingProduct.psh (h : b.IsDecreasingProduct u μ) : b.ContinuousPSH u :=
  h.positive.psh

theorem IsDecreasingProduct.unique (h : b.IsDecreasingProduct u μ) (k : b.IsDecreasingProduct u η) :
    μ = η := by
  let := h.finite
  let := k.finite
  obtain ⟨_,_,s⟩ := h.approximable
  exact measure_eq_of_integral_continuous fun g =>
    tendsto_nhds_unique (h.weak s g) (k.weak s g)

variable [Fintype κ] [CompactSpace M] {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure] {c : ℝ≥0∞}

omit [CompactSpace M] in
/-- The very sequence used for the volume limit also gives positivity
of the current. This uses no convergence of second derivatives. -/
theorem IsMALimit.positiveCurrent (h : b.IsMALimit ν u μ) : b.PositiveCurrent u := by
  obtain ⟨_,_,rep,lim,_⟩ := h.witness
  exact (WeakPSH.of_classical_limit (fun n => (rep n).continuousPSH)
    (fun n => (rep n).twice) lim).positiveCurrent

/-- The conversion is independent of the approximating sequence.
Uniform ellipticity along the sequence is not required. -/
theorem IsMALimit.decreasingProduct (h : b.IsMALimit ν u μ)
    (approx : ∃ v ψ, b.DecreasesTo u v ψ) (fin : c ≠ ∞)
    (scale : ∀ v : a.Potential, a.wedgeMeasure v.metric univ = c • v.volume ν) :
    b.IsDecreasingProduct u (c • μ) := by
  let := h.finite
  have positive := h.positiveCurrent
  refine ⟨positive,μ.smul_finite fin,approx,?_⟩
  intro v ψ seq g
  have lim := positive.psh.tendstoUniformly_of_antitone seq.represents seq.antitone seq.pointwise
  simp only [scale, integral_smul_measure, smul_eq_mul]
  exact (h.tendsto seq.represents lim g).const_mul _

theorem AffineMA.decreasingProduct (solve : b.AffineMA) (hb : b.Smooth)
    (hu : b.ContinuousPSH u) (fin : c ≠ ∞)
    (scale : ∀ v : a.Potential, a.wedgeMeasure v.metric univ = c • v.volume ν) :
    b.IsDecreasingProduct u (c • a.mongeAmpere ν b.metric u) := by
  obtain ⟨v,ψ,r,s,h,t⟩ := solve.decreasing_approximation hb hu
  exact (solve.ma_limit ν (fun _ _ _ => rfl) hu).decreasingProduct
    ⟨v,ψ,r,s,h,t⟩ fin scale

end Kahler.ComplexCover.Potential
