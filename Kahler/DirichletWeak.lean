module

public import Kahler.DirichletChartBound
public import Kahler.ChartL2Pull
public import Kahler.WeakDifferential

/-! # From the Dirichlet completion to genuine weak chart derivatives

The L² part of the norm uses the background, whereas the derivative
uses the moving slice. On each relatively compact chart subdomain the
full cotangent-valued differential extends continuously from the dense
test space. Closedness of the distributional graph identifies the limit.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open MeasureTheory Set

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover ι κ X} (b : a.Potential) (w : a.Partition)
  (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure] (g : b.SameClass)
  (i : κ) {U : Set (ι → ℂ)} (op : IsOpen U) (hd : IsCompact (closure U))
  (sub : closure U ⊆ (a.e i).source)
local notation "W" => (ι → ℂ)
local notation "core" => b.dirichletCore w ν g
local notation "V" => EnergyCore.Space (core)

/-- Constants may depend on the chart region and both metrics. -/
theorem chart_differential_bound :
    ∃ A : ℝ, ∀ ξ : a.Test, ‖testDifferential ν i op hd sub ξ‖ ≤ A * ‖(core).ofTest ξ‖ := by
  obtain ⟨C,hc,cap⟩ := b.dirichletCore_chart_bound w ν g i hd sub
  refine ⟨Real.sqrt C,fun ξ => ?_⟩
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [testDifferential_norm_sq, mul_pow, Real.sq_sqrt hc]
  have mem := test_fderiv_memLp ν i (U := closure U) (by rwa [closure_closure])
    (by rwa [closure_closure]) ξ
  exact (setIntegral_mono_set
    ((memLp_two_iff_integrable_sq_norm mem.aestronglyMeasurable).mp mem)
    (ae_of_all _ fun _ => sq_nonneg _) (Filter.Eventually.of_forall subset_closure)).trans
      (cap ξ).2

def chartDifferential (op : IsOpen U) (hd : IsCompact (closure U))
    (sub : closure U ⊆ (a.e i).source) :
    V →L[ℝ] Lp (W →L[ℝ] ℝ) 2 (ν.restrict U) :=
  (testDifferential ν i op hd sub).extendOfNorm (core).ofTest

theorem chartDifferential_ofTest (ξ : a.Test) :
    b.chartDifferential w ν g i op hd sub ((core).ofTest ξ) =
      testDifferential ν i op hd sub ξ :=
  LinearMap.extendOfNorm_eq (core).denseRange_ofTest
    (b.chart_differential_bound w ν g i op hd sub) ξ

include op hd sub in
/-- The full weak derivative acts on every constant direction, with a
single representative in the dual of the chart model. -/
theorem weak_chartDifferential (u : V) :
    HasWeakDifferentialOn ν U (⇑((core).inclusion u) ∘ a.e i)
      (b.chartDifferential w ν g i op hd sub u) := by
  obtain ⟨P,eq⟩ := b.chartL2Pull ν i op hd sub
  let D := b.chartDifferential w ν g i op hd sub
  let R := P.comp (core).inclusion
  have h : ∀ z : V, HasWeakDifferentialOn ν U (R z) (D z) := by
    refine isClosed_property (core).denseRange_ofTest
      ((isClosed_hasWeakDifferentialOn ν U).preimage (R.continuous.prodMk D.continuous)) ?_
    intro ξ
    have scalar : R ((core).ofTest ξ) =ᵐ[ν.restrict U] ξ.val ∘ a.e i := by
      dsimp only [R, ContinuousLinearMap.comp_apply]
      rw [EnergyCore.inclusion_ofTest]
      exact (eq (b.testL2 ν ξ)).trans (b.chart_ae ν i op hd sub (b.testL2_ae ν ξ))
    have grad : D ((core).ofTest ξ) =ᵐ[ν.restrict U] fderiv ℝ (ξ.val ∘ a.e i) := by
      dsimp only [D]
      rw [chartDifferential_ofTest]
      exact testDifferential_ae ν i op hd sub ξ
    have weak : HasWeakDifferentialOn ν U (ξ.val ∘ a.e i) (fderiv ℝ (ξ.val ∘ a.e i)) :=
      hasWeakDirectionalOn_of_contDiffOn ν op ((a.smooth ξ i).mono (subset_closure.trans sub))
    exact weak.congr scalar.symm grad.symm
  exact (h u).congr (eq _) Filter.EventuallyEq.rfl

/-- Changing an L² representative has no effect on any chart. -/
theorem chartW12_of_energy (u : V) {f : X → ℝ} (hf : (core).inclusion u =ᵐ[b.probability ν] f) :
    a.ChartW12 ν f := by
  intro i U op hd sub
  obtain ⟨P,eq⟩ := b.chartL2Pull ν i op hd sub
  have val := b.chart_ae ν i op hd sub hf
  exact ⟨(Lp.memLp (P ((core).inclusion u))).ae_eq ((eq _).trans val),
    _, Lp.memLp (b.chartDifferential w ν g i op hd sub u),
    (b.weak_chartDifferential w ν g i op hd sub u).congr val Filter.EventuallyEq.rfl⟩

end Kahler.ComplexCover.Potential
