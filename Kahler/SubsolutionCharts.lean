module

public import Kahler.PotentialCharts
public import Kahler.Subsolution

/-! # Moser tests from local Kähler potentials

A pointwise frame computes both contractions, while integration uses
the fixed open coordinates of the atlas. The local representative of
a real scalar need agree with its pullback only near the chosen point.
-/
@[expose] public section
noncomputable section
namespace Kahler
open MeasureTheory Measure ComplexHessian ScalarHessian PotentialChart Filter
open scoped Topology ComplexConjugate Matrix.Norms.Operator

variable {M E V ι κ : Type*} [MeasurableSpace M] [TopologicalSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [MeasurableSpace V] [Fintype ι] [DecidableEq ι] [Fintype κ]
  {μ : Measure M} {ν : Measure V} {a : MovingSlice μ} {s : M → NormalPair ι E}
  {f L : M → ℝ} {F : M → E → ℂ} {param : M → E → M}

/-- Compatibility of the chosen gradient length with the pointwise
frames, common to all tests. Each parametrization is used only at its
center and in a neighborhood of that center. -/
structure MovingSlice.InFrame (a : MovingSlice μ) (s : M → NormalPair ι E)
    (param : M → E → M) : Prop where
  center : ∀ x, param x (s x).x = x
  metric : ∀ x (k : M → ℝ), DifferentiableAt ℝ (k ∘ param x) (s x).x →
    (a.grad k x)^2 =
      gradientSquare (s x).X (s x).Y (s x).w (k ∘ param x) (s x).x

namespace MovingSlice.InFrame

theorem of_frameLength (center : ∀ x, param x (s x).x = x)
    (hgrad : a.grad = frameLength param (fun x => (s x).x)
      (fun x => (s x).X) (fun x => (s x).Y) (fun x => (s x).w)) :
    a.InFrame s param := by
  refine ⟨center, fun x k _ => ?_⟩
  have hw (i : ι) : 0 ≤ (s x).w i := (inv_pos.mpr ((s x).pos i)).le
  rw [hgrad, frameLength, Real.sq_sqrt (gradientSquare_nonneg _ _ _ hw _ _)]

theorem chain (h : a.InFrame s param)
    (hf : ∀ x, DifferentiableAt ℝ (f ∘ param x) (s x).x) : a.Chain f :=
  Chain.of_frame param (fun x => (s x).x) (fun x => (s x).X) (fun x => (s x).Y)
    (fun x => (s x).w) h.center hf h.metric

/-- Pairing and Laplacian for the original scalar, including the
positive determinant density in the ordinary cofactor. -/
theorem contractions (h : a.InFrame s param) (x : M)
    (hf : DifferentiableAt ℝ (f ∘ param x) (s x).x)
    (he : complexify (f ∘ param x) =ᶠ[𝓝 (s x).x] F x)
    (hl : L x = (s x).lap (F x)) :
    RealFlux.Contractions (s x).X (s x).Y
      (CofactorKind.ordinary.field (s x).g (s x).g₀) (F x) (F x)
      (s x).x (s x).density (L x) ((a.grad f x)^2) := by
  have df : DifferentiableAt ℝ (F x) (s x).x :=
    (Complex.ofRealCLM.differentiableAt.comp _ hf).congr_of_eventuallyEq he.symm
  have hr : ∀ᶠ y in 𝓝 (s x).x, conj (F x y) = F x y := by
    filter_upwards [he] with y hy
    rw [← hy, complexify, Complex.conj_ofReal]
  have hc : ScalarHessian.grad (s x).X (s x).Y (complexify (f ∘ param x)) (s x).x =
      ScalarHessian.grad (s x).X (s x).Y (F x) (s x).x := funext fun i => dz_congr _ _ he
  rw [hl, h.metric x f hf]
  unfold gradientSquare
  unfold complexify at hc
  rw [hc]
  exact (s x).contractions (F x) df hr

end MovingSlice.InFrame

namespace Moser

theorem contDiff_softPower (p : ℝ) : ContDiff ℝ 1 (softPower p) := by
  refine contDiff_one_iff_deriv.mpr ⟨fun x => (softPower_hasDerivAt p x).differentiableAt, ?_⟩
  rw [show deriv (softPower p) = softSlope p from funext fun x => (softPower_hasDerivAt p x).deriv]
  exact continuous_softSlope p

/-- A domain containing the globally continuous, chartwise C¹
functions accepts every shifted soft power. -/
theorem softPower_domain {b : PotentialAtlas κ a.volume ν s}
    (test : b.Test .ordinary f f F F) (cf : Continuous f)
    (inDomain : ∀ u : M → ℝ, Continuous u →
      (∀ i, ContDiffOn ℝ 1 (u ∘ (b.chart i).param) (b.chart i).U) → u ∈ a.domain)
    (m p : ℝ) : (fun x => softPower p (f x - m)) ∈ a.domain := by
  refine inDomain _ ((contDiff_softPower p).continuous.comp
    (cf.sub (continuous_const (y := m)))) fun i => ?_
  have h := (test.smooth i).of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)
  exact (contDiff_softPower p).comp_contDiffOn (h.sub (contDiffOn_const (c := m)))

variable [BorelSpace M] [CompactSpace M] [BorelSpace V]
  [FiniteDimensional ℝ V] [IsAddHaarMeasure ν]
  {b : PotentialAtlas κ a.volume ν s}

/-- The frame realization gives the chain rule. The single ordinary
cofactor test of f against itself gives Green's identity. The atlas
requires only C² on each open coordinate domain. -/
theorem Test.of_charts (h : a.InFrame s param)
    (test : b.Test .ordinary f f F F)
    (hf : ∀ x, DifferentiableAt ℝ (f ∘ param x) (s x).x)
    (he : ∀ x, complexify (f ∘ param x) =ᶠ[𝓝 (s x).x] F x)
    (hl : ∀ x, L x = (s x).lap (F x))
    (cf : Continuous f) (cl : Continuous L) (cg : Continuous (a.grad f))
    (domain : ∀ m p : ℝ, 2 ≤ p → (fun x => softPower p (f x - m)) ∈ a.domain) :
    Test a f L := by
  refine ⟨cf, cl, cg, ?_, h.chain hf, domain⟩
  have obs (i : κ) := (test.smooth i).of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)
  exact test.green obs (fun x => h.contractions x (hf x) (he x) (hl x)) cf cl (cg.pow 2)

end Moser
end Kahler
