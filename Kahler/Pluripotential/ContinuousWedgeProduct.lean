module

public import Kahler.Pluripotential.DecreasingProduct
public import Kahler.LocalPowerLimit
public import Kahler.ChartWedgeTest
import Kahler.TopWedgeScale

/-! # Continuous products by weak recursion

The top power is specified by testing the local recursion, without
reference to approximants. On a compact background admitting smooth
decreasing approximations this agrees with the decreasing product.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open Set Filter MeasureTheory
open scoped Topology ENNReal

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace M]
  [MeasurableSpace M] [BorelSpace M] {a : ComplexCover ι κ M} {b : a.Potential}
  {u : M → ℝ} {μ η : Measure M}

structure IsBedfordTaylor (b : a.Potential) (u : M → ℝ) (μ : Measure M) : Prop where
  positive : b.PositiveCurrent u
  finite : IsFiniteMeasure μ
  recursive : ∃ T, b.LocalPowerRecursion ⟨u,positive.psh.continuous⟩ T ∧ ∀ g : C(M,ℝ),
    T (Fintype.card ι) b g = ∫ x, g x ∂μ

omit [BorelSpace M] in
theorem IsBedfordTaylor.psh (h : b.IsBedfordTaylor u μ) : b.ContinuousPSH u :=
  h.positive.psh

variable [CompactSpace M]

theorem IsBedfordTaylor.unique (h : b.IsBedfordTaylor u μ) (k : b.IsBedfordTaylor u η) :
    μ = η := by
  let := h.finite
  let := k.finite
  obtain ⟨T,r,t⟩ := h.recursive
  obtain ⟨S,q,s⟩ := k.recursive
  apply measure_eq_of_integral_continuous
  intro g
  rw [← t, ← s, r.top_unique q]

variable [Fintype κ] {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure] {c : ℝ≥0∞}
  {v : ℕ → a.Potential} {ψ : ℕ → M → ℝ}

private theorem recursive_limit (hu : Continuous u) (rep : ∀ j, b.Represents (v j) (ψ j))
    (lim : TendstoUniformly ψ u atTop)
    (scale : ∀ w : a.Potential, a.wedgeMeasure w.metric univ = c • w.volume ν) :
    ∃ T, b.LocalPowerRecursion ⟨u,hu⟩ T ∧ ∀ g : C(M,ℝ),
      Tendsto (fun j => ∫ x, g x ∂a.wedgeMeasure (v j).metric univ)
        atTop (𝓝 (T (Fintype.card ι) b g)) := by
  let φ (j : ℕ) : C(M,ℝ) := ⟨ψ j,(rep j).continuousPSH.continuous⟩
  have conv : Tendsto φ atTop (𝓝 (⟨u,hu⟩ : C(M,ℝ))) :=
    ContinuousMap.tendsto_iff_tendstoUniformly.mpr lim
  obtain ⟨T,r,h⟩ := exists_powerRecursion ν (φ := φ) rep conv scale
  refine ⟨T,r.localize ν h,fun g => ?_⟩
  simpa only [mixedPower_top,scale,integral_smul_measure,smul_eq_mul] using
    h (Fintype.card ι) b g

theorem IsDecreasingProduct.bedfordTaylor (h : b.IsDecreasingProduct u μ)
    (scale : ∀ w : a.Potential, a.wedgeMeasure w.metric univ = c • w.volume ν) :
    b.IsBedfordTaylor u μ := by
  obtain ⟨v,ψ,s⟩ := h.approximable
  have lim := h.psh.tendstoUniformly_of_antitone s.represents s.antitone s.pointwise
  obtain ⟨T,r,l⟩ := recursive_limit h.psh.continuous s.represents lim scale
  exact ⟨h.positive,h.finite,T,r,fun g => tendsto_nhds_unique (l g) (h.weak s g)⟩

theorem AffineMA.bedfordTaylor (solve : b.AffineMA) (hb : b.Smooth)
    (hu : b.ContinuousPSH u) (fin : c ≠ ∞)
    (scale : ∀ w : a.Potential, a.wedgeMeasure w.metric univ = c • w.volume ν) :
    b.IsBedfordTaylor u (c • a.mongeAmpere ν b.metric u) :=
  (solve.decreasingProduct hb hu fin scale).bedfordTaylor scale

variable [Nonempty M]

/-- Uniform convergence suffices. Neither monotonicity nor convergence of
the spatial Hessians is assumed. -/
theorem IsBedfordTaylor.tendsto (h : b.IsBedfordTaylor u μ)
    (rep : ∀ j, b.Represents (v j) (ψ j)) (lim : TendstoUniformly ψ u atTop) (g : C(M,ℝ)) :
    Tendsto (fun j => ∫ x, g x ∂a.wedgeMeasure (v j).metric univ)
      atTop (𝓝 (∫ x, g x ∂μ)) := by
  obtain ⟨_,_,_,scale⟩ := a.exists_wedgeScale MeasureTheory.volume
  obtain ⟨T,r,t⟩ := recursive_limit h.psh.continuous rep lim scale.metric
  obtain ⟨S,q,s⟩ := h.recursive
  rw [← s,← r.top_unique q]
  exact t g

theorem AffineMA.bedfordTaylor_iff (solve : b.AffineMA) (hb : b.Smooth) :
    b.IsBedfordTaylor u μ ↔ b.IsDecreasingProduct u μ := by
  obtain ⟨_,_,_,scale⟩ := a.exists_wedgeScale MeasureTheory.volume
  refine ⟨fun h => ?_,fun h => h.bedfordTaylor scale.metric⟩
  obtain ⟨v,ψ,p,s,anti,lim⟩ := solve.decreasing_approximation hb h.psh
  exact ⟨h.positive,h.finite,⟨v,ψ,p,s,anti,lim⟩,fun seq =>
    h.tendsto seq.represents
      (h.psh.tendstoUniformly_of_antitone seq.represents seq.antitone seq.pointwise)⟩

/-- In any chart the recursive top power is the distributional limit
of the full Hessian determinant with the complex orientation. -/
theorem IsBedfordTaylor.chart_limit (h : b.IsBedfordTaylor u μ)
    (rep : ∀ j, b.Represents (v j) (ψ j)) (lim : TendstoUniformly ψ u atTop)
    (i : κ) {g : (ι → ℂ) → ℝ} (hg : Continuous g) (hc : HasCompactSupport g)
    (hs : tsupport g ⊆ (a.e i).source) :
    Tendsto (fun j => ((Nat.factorial (Fintype.card ι) : ℝ) * 2 ^ Fintype.card ι) *
      ∫ y, g y * ((v j).metric i y).det.re ∂MeasureTheory.volume)
      atTop (𝓝 (∫ x, chartTest (a.e i) hg hc hs x ∂μ)) := by
  simpa only [fun j => (v j).wedgeMeasure_test i hg hc hs] using
    h.tendsto rep lim (chartTest (a.e i) hg hc hs)

end Kahler.ComplexCover.Potential
