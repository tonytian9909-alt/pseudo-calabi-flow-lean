module

public import Kahler.ScalarLinear
public import Kahler.ChartTransition
public import Kahler.ReferenceAtlas
public import Kahler.ForwardTrace
public import Kahler.SubsolutionCharts
public import PCF.W1pEstimate.Static.Oscillation
import Mathlib.Tactic.Linarith

/-! # Four oscillation tests in a common point frame

The background metric is normal and the moving one is diagonal. The
reference atlas uses the same point coordinates with all weights equal
to one. The only scalars to transform in the moving atlas are φ and P.
No assumptions on the flow or on the size of the density occur here.
-/
@[expose] public section
noncomputable section
open Kahler ComplexHessian ScalarHessian RealFlux MeasureTheory Measure Filter
open scoped Topology ComplexConjugate Matrix.Norms.Operator

variable {ι E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

open Kahler.PotentialChart
variable [Fintype ι] [DecidableEq ι] {X κ : Type*} [Fintype κ] [MeasurableSpace X] [MetricSpace X]
  [MeasurableSpace V] {ν : Measure X} {ω : Measure V}
  {a b : MovingSlice ν} {s : X → NormalPair ι E} {q : X → E → X}
  {f g L D φ P : X → ℝ} {F G : X → E → ℂ}

namespace PCF.ContinuationEstimates.Static.OscillationTests
open PotentialChart

theorem reference_lap (z : NormalPair ι E) :
    z.reference.lap z.phi = Wedge.trace z.a - Fintype.card ι := by
  have h : z.reference.w = fun _ => 1 := by simp [NormalPair.reference, NormalPair.w, funext_iff]
  rw [NormalPair.lap, h]
  change z.normalLap z.phi = _
  linarith only [z.S_re, z.S_re_eq]

/-- The gradient is a length. Nonnegativity and the squared chain rule
both follow from the usual square-root definition in these coordinates. -/
structure Charts (A : PotentialAtlas κ a.volume ω s) (q : X → E → X) : Prop where
  cut : A.Cutoffs q
  frame : a.InFrame s q
  length : ∀ f x, DifferentiableAt ℝ (f ∘ q x) (s x).x → 0 ≤ a.grad f x
  domain : ∀ h : X → ℝ, Continuous h →
    (∀ i, ContDiffOn ℝ 1 (h ∘ (A.chart i).param) (A.chart i).U) → h ∈ a.domain

/-- Agreement with the local representative is needed on a neighborhood,
because length is calculated using the derivative of the pullback. -/
structure Scalar (A : PotentialAtlas κ a.volume ω s) (q : X → E → X)
    (f : X → ℝ) (F : X → E → ℂ) : Prop where
  scalar : A.Scalar f F
  smooth : ∀ x, ContDiffAt ℝ 2 (F x) (s x).x
  agrees : ∀ x, complexify (f ∘ q x) =ᶠ[𝓝 (s x).x] F x

variable {A : PotentialAtlas κ a.volume ω s}

theorem Charts.of_frameLength (cut : A.Cutoffs q)
    (length : a.grad = MovingSlice.frameLength q (fun x => (s x).x)
      (fun x => (s x).X) (fun x => (s x).Y) (fun x => (s x).w))
    (domain : ∀ h : X → ℝ, Continuous h →
      (∀ i, ContDiffOn ℝ 1 (h ∘ (A.chart i).param) (A.chart i).U) → h ∈ a.domain) :
    Charts A q :=
  ⟨cut, .of_frameLength cut.center length,
    fun f x _ => by rw [length]; exact Real.sqrt_nonneg _, domain⟩

theorem Scalar.linear (u : Scalar A q f F) (v : Scalar A q g G) (r t : ℝ) :
    Scalar A q (fun x => r*f x+t*g x) (fun x z => (r:ℂ)*F x z+(t:ℂ)*G x z) where
  scalar := u.scalar.linear v.scalar u.smooth v.smooth r t
  smooth x := (contDiffAt_const.mul (u.smooth x)).add (contDiffAt_const.mul (v.smooth x))
  agrees x := by
    filter_upwards [u.agrees x, v.agrees x] with y hy hz
    simp [← hy, ← hz, complexify]

variable [BorelSpace X] [CompactSpace X] [BorelSpace V] [FiniteDimensional ℝ V]
  [IsAddHaarMeasure ω]

/-- Green, admissibility and all three continuity assertions follow
from the fixed charts and the common pointwise length convention. -/
theorem Scalar.test (u : Scalar A q f F) (h : Charts A q)
    (lap : ∀ x, L x = (s x).lap (F x)) : Moser.Test a f L := by
  have t := u.scalar.test u.scalar h.cut .ordinary
  have df (x : X) : DifferentiableAt ℝ (f ∘ q x) (s x).x := by
    have d := (u.smooth x).differentiableAt (by norm_num)
    exact Complex.reCLM.differentiableAt.comp _ (d.congr_of_eventuallyEq (u.agrees x))
  have cf := u.scalar.continuous h.cut
  have parts := t.continuous_contractions h.cut.sections
    (fun i => (t.smooth i).of_le (by norm_num))
    (fun x => h.frame.contractions x (df x) (u.agrees x) (lap x))
  have cg : Continuous (a.grad f) := parts.2.sqrt.congr fun x =>
    Real.sqrt_sq (h.length f x (df x))
  exact Moser.Test.of_charts h.frame t df u.agrees lap cf parts.1 cg
    (fun m p _ => Moser.softPower_domain t cf h.domain m p)

/-- Reuse the same scalar inputs for both signs of the pressure. -/
theorem Scalar.linear_test (u : Scalar A q f F) (v : Scalar A q g G) (h : Charts A q)
    (lf : ∀ x, L x = (s x).lap (F x)) (lg : ∀ x, D x = (s x).lap (G x)) (r t : ℝ) :
    Moser.Test a (fun x => r*f x+t*g x) (fun x => r*L x+t*D x) := by
  refine (u.linear v r t).test h fun x => ?_
  rw [lf, lg]
  exact (lap_linear (s x).X (s x).Y (s x).w r t (u.smooth x) (v.smooth x)).symm

/-- The Green tests of φ and −φ use only the potential difference.
Both signed trace terms are nonnegative before subtracting n. -/
theorem Scalar.potential_tests {κ₀ : Type*} [Fintype κ₀]
    {B : PotentialAtlas κ₀ b.volume ω (fun x => (s x).reference)}
    (pot : Scalar A q φ (fun x => (s x).phi))
    (fixed : Charts B q) (moving : Charts A q)
    (φ₀ : B.Scalar φ (fun x => (s x).phi)) :
    PotentialTests b a (Fintype.card ι) φ (fun x => Wedge.trace (s x).a)
      (fun x => Wedge.trace (s x).w) := by
  have base : Scalar B q φ (fun x => (s x).phi) := ⟨φ₀, pot.smooth, pot.agrees⟩
  have lφ (x : X) : Fintype.card ι - Wedge.trace (s x).w = (s x).lap (s x).phi :=
    (s x).lap_phi.symm
  refine ⟨fun x => (s x).referenceTrace_nonneg,
    fun x => Finset.sum_nonneg (fun i _ => (s x).w_nonneg i),
    base.test fixed (fun x => (reference_lap (s x)).symm), ?_⟩
  simpa only [zero_mul, zero_add, neg_one_mul, neg_sub, Pi.neg_def] using
    pot.linear_test pot moving lφ lφ 0 (-1)

/-- The pressure subtraction cancels the entire inverse trace in the
lower bound, leaving only |R₀| + c n. The same c is the reference
Ricci bound in both pressure tests. -/
theorem of_charts {κ₀ : Type*} [Fintype κ₀]
    {B : PotentialAtlas κ₀ b.volume ω (fun x => (s x).reference)}
    {c R₀ : ℝ}
    (fixed : Charts B q) (moving : Charts A q)
    (φ₀ : B.Scalar φ (fun x => (s x).phi))
    (φ₁ : A.Scalar φ (fun x => (s x).phi))
    (agrees : ∀ x, complexify (φ ∘ q x) =ᶠ[𝓝 (s x).x] (s x).phi)
    (pr : Scalar A q P F)
    (poisson : ∀ x, (s x).lap (F x) = R₀ - (s x).traceRicci)
    (ric : ∀ x i, |((s x).ricci (s x).g₀ i i).re| ≤ c) :
    OscillationTests b a (Fintype.card ι) c R₀ φ P (fun x => Wedge.trace (s x).a)
      (fun x => Wedge.trace (s x).w) (fun x => (s x).traceRicci) := by
  have dφ (x : X) : ContDiffAt ℝ 2 (s x).phi (s x).x :=
    (s x).smooth_phi.of_le (by norm_num)
  have pot : Scalar A q φ (fun x => (s x).phi) := ⟨φ₁, dφ, agrees⟩
  have t := pot.potential_tests fixed moving φ₀
  have lφ (x : X) : Fintype.card ι - Wedge.trace (s x).w = (s x).lap (s x).phi :=
    (s x).lap_phi.symm
  have lp (x : X) : R₀ - (s x).traceRicci = (s x).lap (F x) := (poisson x).symm
  refine ⟨t.forward, t.inverse,
    fun x => (s x).traceRicci_bound (ric x), pr.scalar.continuous moving.cut,
    t.fixed, t.moving, ?_, ?_⟩
  · simpa only [one_mul, neg_mul, ← sub_eq_add_neg] using pr.linear_test pot moving lp lφ 1 (-c)
  · simpa only [one_mul, neg_mul, ← sub_eq_add_neg] using
      pr.linear_test pot moving lp lφ (-1) (-c)

omit [CompactSpace X] in
theorem reference_volume (fixed : b.volume = ν)
    (log : ∀ x, a.F x = ((s x).F (s x).x).re) :
    b.volume = PotentialAtlas.otherVolume a.volume s := by
  have he (x : X) : (s x).reverseLogAt = -a.F x := by
    rw [NormalPair.reverseLogAt, NormalPair.reverseLogDensity_eq, Complex.neg_re, log]
  have h := exp_density_inv (ν := ν) (μ := a.volume) a.continuous rfl
  refine fixed.trans (h.trans (congrArg a.volume.withDensity ?_))
  exact funext fun x => congrArg (fun t => ENNReal.ofReal (Real.exp t)) (he x).symm

omit [CompactSpace X] [FiniteDimensional ℝ V] [IsAddHaarMeasure ω] in
theorem Charts.reference (h : Charts A q)
    (hv : b.volume = PotentialAtlas.otherVolume a.volume s)
    (frame : b.InFrame (fun x => (s x).reference) q)
    (nonneg : ∀ f x, DifferentiableAt ℝ (f ∘ q x) (s x).x → 0 ≤ b.grad f x)
    (domain : ∀ f : X → ℝ, Continuous f →
      (∀ i, ContDiffOn ℝ 1 (f ∘ (A.chart i).param) (A.chart i).U) → f ∈ b.domain) :
    Charts (a := b) (A.reference h.cut.sections hv) q :=
  ⟨A.reference_cutoffs _ hv h.cut, frame, nonneg, fun f cf df =>
    domain f cf fun i => by
      have d := df i
      rw [A.reference_param h.cut.sections hv i, A.reference_source h.cut.sections hv i] at d
      exact d⟩

omit [CompactSpace X] [FiniteDimensional ℝ V] [IsAddHaarMeasure ω] in
/-- A common scalar and the opposite atlas for the two potential tests. -/
theorem potential_charts (moving : Charts A q)
    (tr : A.Transitions q) (fixed : b.volume = ν)
    (log : ∀ x, a.F x = ((s x).F (s x).x).re)
    (frame : b.InFrame (fun x => (s x).reference) q)
    (nonneg : ∀ f x, DifferentiableAt ℝ (f ∘ q x) (s x).x → 0 ≤ b.grad f x)
    (domain : ∀ h : X → ℝ, Continuous h →
      (∀ i, ContDiffOn ℝ 1 (h ∘ (A.chart i).param) (A.chart i).U) → h ∈ b.domain)
    (pot : ∀ x, (s x).phi =ᶠ[𝓝 (s x).x] complexify (φ ∘ q x)) :
    ∃ B : PotentialAtlas κ b.volume ω (fun x => (s x).reference),
      Charts B q ∧ B.Scalar φ (fun x => (s x).phi) ∧ Scalar A q φ (fun x => (s x).phi) := by
  have hv := reference_volume fixed log
  have d (x : X) : ContDiffAt ℝ 2 (s x).phi (s x).x := (s x).smooth_phi.of_le (by norm_num)
  have hφ := tr.scalar d pot
  exact ⟨_, moving.reference hv frame nonneg domain, A.reference_scalar _ hv hφ,
    hφ, d, fun x => (pot x).symm⟩

/-- One moving-volume atlas suffices. Reuse its charts for the fixed
metric using the inverse density. The coordinates and the two scalar
germs supply all transformations, including those for both signs. -/
theorem of_transitions {c R₀ : ℝ} (moving : Charts A q)
    (tr : A.Transitions q) (fixed : b.volume = ν)
    (log : ∀ x, a.F x = ((s x).F (s x).x).re)
    (frame : b.InFrame (fun x => (s x).reference) q)
    (nonneg : ∀ f x, DifferentiableAt ℝ (f ∘ q x) (s x).x → 0 ≤ b.grad f x)
    (domain : ∀ h : X → ℝ, Continuous h →
      (∀ i, ContDiffOn ℝ 1 (h ∘ (A.chart i).param) (A.chart i).U) → h ∈ b.domain)
    (pot : ∀ x, (s x).phi =ᶠ[𝓝 (s x).x] complexify (φ ∘ q x))
    (dp : ∀ x, ContDiffAt ℝ 2 (F x) (s x).x)
    (pr : ∀ x, F x =ᶠ[𝓝 (s x).x] complexify (P ∘ q x))
    (poisson : ∀ x, (s x).lap (F x) = R₀ - (s x).traceRicci)
    (ric : ∀ x i, |((s x).ricci (s x).g₀ i i).re| ≤ c) :
    OscillationTests b a (Fintype.card ι) c R₀ φ P (fun x => Wedge.trace (s x).a)
      (fun x => Wedge.trace (s x).w) (fun x => (s x).traceRicci) := by
  obtain ⟨_, base, φ₀, hφ⟩ := potential_charts moving tr fixed log frame nonneg domain pot
  exact of_charts base moving φ₀ hφ.scalar hφ.agrees
    ⟨tr.scalar dp pr, dp, fun x => (pr x).symm⟩ poisson ric

/-- Pointwise lower bounds before the median argument. The signed
pressure estimate covers both ±1, and any multiplier of absolute value
at most one. In particular the inverse trace costs no uniform constant. -/
theorem lap_lower (z : NormalPair ι E) {c R₀ e : ℝ} {p : E → ℂ}
    (dp : ContDiffAt ℝ 2 p z.x) (poisson : z.lap p = R₀ - z.traceRicci)
    (ric : ∀ i, |(z.ricci z.g₀ i i).re| ≤ c) (he : |e| ≤ 1) :
    -(Fintype.card ι : ℝ) ≤ z.reference.lap z.phi ∧
    -(Fintype.card ι : ℝ) ≤ z.lap (fun y => -z.phi y) ∧
    -(|R₀| + c * Fintype.card ι) ≤ z.lap (fun y => (e:ℂ)*p y+((-c:ℝ):ℂ)*z.phi y) := by
  have dφ : ContDiffAt ℝ 2 z.phi z.x := z.smooth_phi.of_le (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · rw [reference_lap]
    linarith only [z.referenceTrace_nonneg]
  · have h := lap_linear z.X z.Y z.w (-1) 0 dφ dφ
    simp only [Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_zero, neg_one_mul,
      zero_mul, add_zero] at h
    have hw : 0 ≤ Wedge.trace z.w := Finset.sum_nonneg fun i _ => z.w_nonneg i
    change z.lap (fun y => -z.phi y) = -z.lap z.phi at h
    rw [h, z.lap_phi]
    linarith only [hw]
  · have h : |e * z.lap p| ≤ |R₀| + c * Wedge.trace z.w := by
      rw [abs_mul, poisson]
      exact (mul_le_of_le_one_left (abs_nonneg _) he).trans
        ((abs_sub _ _).trans (add_le_add le_rfl (z.traceRicci_bound ric)))
    have l := lap_linear z.X z.Y z.w e (-c) dp dφ
    change z.lap _ = e*z.lap p+(-c)*z.lap z.phi at l
    rw [l, z.lap_phi]
    linarith only [(abs_le.mp h).1]

end PCF.ContinuationEstimates.Static.OscillationTests
