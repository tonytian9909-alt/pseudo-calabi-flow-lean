module

public import PCF.W1pEstimate.Evolution.DensityContractions
public import PCF.W1pEstimate.Static.PressureCutoff
public import Kahler.TimeIntegral
import Mathlib.Tactic.Linarith

/-! # The spatial part of the density evolution

Apply the pressure flux to F with the multiplier ΔP. In the mixed
flux exchange the two slots, so that the weight derivative vanishes.
The data depend only on one slice. The output uses the evolution
normalization, including the factor p in the multiplier.
-/
@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.Pressure
open Kahler MeasureTheory Measure Static.Pressure
open scoped ComplexConjugate Topology Matrix.Norms.Operator

variable {ι X E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MetricSpace X] [MeasurableSpace X]

/-- Both computations use the same moving unitary frame and functions. -/
structure DensityFrame (ι X E : Type*) [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  s : X → NormalPair ι E
  P : X → E → ℂ

namespace DensityFrame
variable (b : DensityFrame ι X E) (δ : ℝ)

def F (x : X) := (b.s x).reverseLogDensity
def U (x : X) := (b.s x).weightedNorm δ (b.F x) (b.F x)
def D (x : X) := (b.s x).normalLap (b.P x)
def L (x : X) := (b.s x).normalLap (b.F x)
def S (x : X) := (b.s x).normalPairing (b.F x) ((b.s x).complexLap (b.P x))
def H (x : X) := (b.s x).mixedEnergy (b.F x)
def W (x : X) := -mixedTrace (b.s x) (b.F x) (b.P x)
def G (x : X) := ((b.s x).normSq (b.U δ x) (b.s x).x).re
def J (x : X) := (b.s x).normalPairing (b.U δ x) (b.F x)
def lap (x : X) := (b.s x).normalLap (b.U δ x)
def M₁ (x : X) := mixedAlong (b.s x) (b.F x) (b.U δ x) (b.P x)
def M₃ (x : X) := mixedHessian (b.s x) (b.F x) (b.P x)

structure Represents (a : Slice X) : Prop where
  density : a.F = globalF b.s
  gradient : ∀ x, a.g x = ((b.s x).normSq (b.F x) (b.s x).x).re
  pressure : ∀ x, a.Q x = ((b.s x).normSq (b.P x) (b.s x).x).re
  trace : ∀ x, a.R x = 1 + Wedge.trace (b.s x).a

structure Regular : Prop where
  cd : Continuous b.D
  cl : Continuous b.L
  cs : Continuous b.S
  ch : Continuous b.H
  cg : Continuous (b.G δ)
  cj : Continuous (b.J δ)
  cw : Continuous b.W
  cu : Continuous (b.lap δ)
  c₁ : Continuous (b.M₁ δ)
  c₃ : Continuous b.M₃

variable {κ V : Type*} [Fintype κ] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [MeasurableSpace V] {ν : Measure V} (a : Slice X)

/-- Three scalar Hessians are involved. The derivatives of ΔP and U
are taken as covectors, so no third-order change of coordinates is needed. -/
structure Tests (z : Atlas κ a.μ ν b.s) : Prop where
  hp : ∀ i, ContDiffOn ℝ 3 (globalP b.s b.P ∘ (z.chart i).param) (z.chart i).U
  hu : ∀ i, ContDiffOn ℝ 2 (a.u δ ∘ (z.chart i).param) (z.chart i).U
  hf : ∀ i, ContDiffOn ℝ 2 (a.F ∘ (z.chart i).param) (z.chart i).U
  uu : ∀ i, (z.chart i).Transforms (a.u δ) (a.u δ) (b.U δ) (b.U δ)
  pu : ∀ i, (z.chart i).Transforms (globalP b.s b.P) (a.u δ) b.P (b.U δ)
  ff : ∀ i, (z.chart i).Transforms a.F a.F b.F b.F
  fd : ∀ i, (z.chart i).Transforms a.F b.D b.F (fun x => (b.s x).complexLap (b.P x))

variable {a b δ} {C m p B A : ℝ} {q : X → E → X} {z : Atlas κ a.μ ν b.s}

omit [MeasurableSpace X] [MetricSpace X] in
private theorem realF (x : X) : ∀ᶠ y in 𝓝 (b.s x).x, conj (b.F x y) = b.F x y :=
  (b.s x).real_reverseLogDensity

omit [MeasurableSpace X] [MetricSpace X] in
private theorem diffF (x : X) : DifferentiableAt ℝ (b.F x) (b.s x).x :=
  (b.s x).smooth_reverseLogDensity.differentiableAt (by norm_num)

variable [BorelSpace X] [CompactSpace X] [BorelSpace V] [FiniteDimensional ℝ V]
  [IsAddHaarMeasure ν]

theorem Tests.ordinary (t : b.Tests δ a z) (cut : z.Cutoffs q) (v : b.Represents a)
    (d : PoissonData b.s b.P C m) (rp : ∀ x, ∀ᶠ y in 𝓝 (b.s x).x, conj (b.P x y) = b.P x y)
    (c : b.Regular δ) : a.densityFlux δ b.D b.L b.S (b.J δ) := by
  have hd (i : κ) := (z.chart i).smooth_normalLap (t.pu i) (t.hp i)
    (fun x => (d.smooth x).differentiableAt (by norm_num)) rp
  have e : (fun x => (b.s x).normalPairing (b.F x) (b.F x)) = a.g :=
    funext fun x => ((b.s x).normalPairing_self _).trans (v.gradient x).symm
  have r := Signed.weightedFlux_of_atlas z δ diffF realF t.hf
    (fun i => (t.hu i).of_le (by norm_num)) (fun i => (t.hf i).of_le (by norm_num)) hd
    (fun i => (t.ff i).combine (t.uu i)) t.ff t.fd (cut.ordinary t.hf t.ff)
    a.contU a.contF c.cd c.cl (e.symm ▸ a.contG) c.cs c.cj
  simp only [show ∀ x, (b.s x).normalPairing (b.F x) (b.F x) = a.g x from
    fun x => congrFun e x] at r
  exact r

theorem Tests.mixed (t : b.Tests δ a z) (cut : z.Cutoffs q)
    (d : PoissonData b.s b.P C m) (rp : ∀ x, ∀ᶠ y in 𝓝 (b.s x).x, conj (b.P x y) = b.P x y)
    (c : b.Regular δ) :
    Signed.mixedFlux a.μ (a.u δ) (fun x => Real.exp (δ*a.F x^2)) (-b.W) (b.M₁ δ) 0 b.M₃ := by
  have hp (i : κ) := (t.hp i).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  have dp (x : X) := (d.smooth x).differentiableAt (by norm_num)
  have hc := cut.mixed t.hf hp t.ff t.pu diffF realF dp rp
  have he : (fun x => 2*δ*a.F x*mixedAlong (b.s x) (b.F x) (b.F x) (b.P x)) = 0 := by
    funext
    rw [mixedAlong_self, mul_zero, Pi.zero_apply]
  have h := Signed.mixedFlux.of_atlas z δ diffF realF dp rp t.hf
    (fun i => (t.hu i).of_le (by norm_num)) (fun i => (t.hf i).of_le (by norm_num)) hp
    (fun i => (t.ff i).combine (t.uu i)) t.ff t.pu hc a.contU a.contF
    (by simpa only [W, Pi.neg_def, neg_neg] using c.cw.neg) c.c₁
    (by rw [he]; exact continuous_zero) c.c₃
  rw [he] at h
  simp only [W, Pi.neg_def, neg_neg]
  exact h

theorem Tests.spatial (t : b.Tests δ a z) (cut : z.Cutoffs q) (v : b.Represents a)
    (hf : ∀ x, ContDiffAt ℝ 3 (b.F x) (b.s x).x) (c : b.Regular δ) :
    TimeIntegral.Spatial a.μ (a.u δ) (b.lap δ) b.L (b.G δ) a.g (b.J δ) := by
  have hu (i : κ) := (t.hu i).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  refine ⟨a.contU, a.u_nonneg, c.cu, c.cl, c.cg, a.contG, c.cj,
    fun x => (b.s x).normSq_nonneg _, a.g_nonneg, ?_, ?_, ?_⟩
  · intro x
    rw [v.gradient]
    exact (b.s x).normalPairing_gram _ _
  · have du (x : X) : DifferentiableAt ℝ (b.U δ x) (b.s x).x :=
      (b.s x).diff_weightedNorm δ (hf x) (diffF x)
    have ru (x : X) : ∀ᶠ y in 𝓝 (b.s x).x, conj (b.U δ x y) = b.U δ x y :=
      (b.s x).real_weightedNorm δ (b.F x) (realF x)
    have e : (fun x => (b.s x).normalPairing (b.U δ x) (b.U δ x)) = b.G δ :=
      funext fun x => (b.s x).normalPairing_self _
    have h := (cut.ordinary t.hu t.uu).ordinary hu t.hu t.uu du ru a.contU c.cu (e.symm ▸ c.cg)
    rw [e] at h
    exact h
  · exact (cut.ordinary t.hf t.ff).ordinary hu t.hf (fun i => (t.ff i).combine (t.uu i))
      diffF realF a.contU c.cl c.cj

/-- (4.159)–(4.163) on a single moving slice. -/
def Tests.contractions (t : b.Tests δ a z) (cut : z.Cutoffs q) (v : b.Represents a)
    (d : PoissonData b.s b.P C m) (rp : ∀ x, ∀ᶠ y in 𝓝 (b.s x).x, conj (b.P x y) = b.P x y)
    (c : b.Regular δ) (hp : 2 ≤ p) (hδ : 0 ≤ δ) (hf : ∀ x, |a.F x| ≤ B)
    (cost : Slice.contractionCost p δ B (max |m| C) (Fintype.card ι) ≤ A) :
    a.Contractions p δ A (∫ x, a.dirichlet p δ (b.G δ) x ∂a.μ)
      (a.tested p δ b.H) (a.tested p δ b.W) (2*a.tested p δ b.S) := by
  have hf₂ (x : X) : ContDiffAt ℝ 2 (b.F x) (b.s x).x :=
    (b.s x).smooth_reverseLogDensity
  refine a.contractions_of_green hp hδ hf c.cd c.cl c.cs c.ch c.cg c.cj c.cw c.c₁ c.c₃
    (fun x => (b.s x).normSq_nonneg _) (fun x => (b.s x).mixedEnergy_nonneg _) ?_ ?_ ?_ ?_ ?_
    (t.ordinary cut v d rp c) (t.mixed cut d rp c) cost
  · intro x
    rw [v.trace]
    exact d.lap x
  · intro x
    rw [L, (b.s x).normalLap_eq, H, (b.s x).mixedEnergy_eq (hf₂ x)]
    have h := MixedGradient.trace_sq (ComplexHessian.gram (b.s x).X (b.s x).Y (b.F x) (b.s x).x)
    have h' := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2 |>.trans h
    rw [sq_abs] at h'
    exact h'
  · intro x
    rw [v.gradient]
    exact (b.s x).normalPairing_gram _ _
  · intro x
    rw [v.gradient, v.pressure]
    exact mixedAlong_sq (b.s x) _ _ _
  · intro x
    rw [v.gradient, v.pressure]
    exact mixedHessian_sq (b.s x) (hf₂ x) _

end DensityFrame
end PCF.ContinuationEstimates.Pressure
