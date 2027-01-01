module

public import PCF.W1pEstimate.Static.PressureRegular
import Mathlib.Tactic.Linarith

/-! # One-scale mollification and the two static pressure estimates

Smooth approximants are local representatives of the scalar value
function. The loss in the trace coefficient is evaluated at one fixed
positive radius. All cutoffs and changes of frame use the same atlas.
-/
@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.Static.Pressure
open Kahler MeasureTheory Measure
open scoped ComplexConjugate Topology

variable {ι X E κ V : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [MetricSpace X] [MeasurableSpace X] [CompactSpace X] [BorelSpace X]
  [Fintype κ] [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
  [BorelSpace V] [FiniteDimensional ℝ V] {μ : Measure X} [IsFiniteMeasure μ]
  {ν : Measure V} [IsAddHaarMeasure ν] {s : X → NormalPair ι E} {P : X → E → ℂ}
  {z : Atlas κ μ ν s} {q : X → E → X}
  {p K V₀ C m A B D C₁ C₂ ε : ℝ} {w : ℝ → ℝ}

/-- At a chosen positive scale, only the smooth probe produced by
`SmoothingScale.Smooths` has to be put into the geometric estimates. -/
theorem mollified_of_atlas {T : Type*} {val : T → X → ℝ} {d : T → ℝ}
    {σ : SmoothingScale w ε} (sm : σ.Smooths val d)
    (hp : 2 ≤ p) (hk : 2 ≤ K) (hD : 0 ≤ D) (hε : ε ≤ tolerance K D)
    (cut : z.Cutoffs q) (base : z.Background)
    (data : PoissonData s P C m)
    (rp : ∀ x, ∀ᶠ y in 𝓝 (s x).x, conj (P x y) = P x y)
    (lift : T → X → E → ℂ)
    (value : ∀ v x, (lift v x (s x).x).re = val v x)
    (realLift : ∀ v x, ∀ᶠ y in 𝓝 (s x).x, conj (lift v x y) = lift v x y)
    (compare : ∀ v, d v < 1/σ.r → d v < 1/σ.r^2 → ApproximationBounds s (lift v) C₁ C₂ σ.r)
    (tests : ∀ v, z.Tests P (P-lift v) K)
    (hA : nearCost p K (tolerance K D + σ.W σ.r) C (max |m| C) ((C₁/σ.r)^2) (C₂/σ.r^2) ≤ A)
    (hB : densityCost (Fintype.card ι) p ≤ B) :
    MollifiedTest μ p K D A B σ.W σ.r (globalP s P)
      (fun x => ((s x).normSq (P x) (s x).x).re)
      (fun x => 1 + Wedge.trace (s x).a)
      (fun x => ((s x).normSq (s x).reverseLogDensity (s x).x).re) := by
  apply MollifiedTest.of_scale sm
  intro v _ h h₁ h₂
  have a := compare v h₁ h₂
  have dz (x : X) : DifferentiableAt ℝ ((P-lift v) x) (s x).x :=
    ((data.smooth x).differentiableAt (by norm_num)).sub
      ((a.smooth x).differentiableAt (by norm_num))
  have rz (x : X) : ∀ᶠ y in 𝓝 (s x).x, conj ((P-lift v) x y) = (P-lift v) x y := by
    filter_upwards [rp x, realLift v x] with y hp' ha
    simp only [Pi.sub_apply, map_sub, hp', ha]
  have he (x : X) : ((P-lift v) x (s x).x).re = globalP s P x - val v x := by
    rw [Pi.sub_apply, Pi.sub_apply, Complex.sub_re, value]
    rfl
  have hs (x : X) : |((P-lift v) x (s x).x).re| ≤ tolerance K D + σ.W σ.r :=
    (congrArg abs (he x)).trans_le (h x).le
  have ck := (tolerance_spec hk hD
    (add_nonneg (tolerance_pos hk hD).le (σ.mod.nonneg _ σ.pos.le))
    (by linarith only [σ.small, hε])).2
  have c := (tests v).regular cut base data.smooth rp dz rz
  have g := (tests v).identities data.smooth rp dz rz c
  have ht := nearTest_of_potentials hp (by linarith : 0 ≤ K) hD data a rz hs ck c g hA hB
  dsimp only [fields] at ht
  simp only [he] at ht
  exact ht

/-- Unshifted pressure test with the chart identities and all the
continuity properties proved on the chosen atlas. -/
theorem boundedTest_of_atlas (hp : 2 ≤ p) (hv : 0 ≤ V₀) (hk : 0 ≤ K)
    (cut : z.Cutoffs q) (base : z.Background) (tests : z.Tests P P K)
    (data : PoissonData s P C m)
    (rp : ∀ x, ∀ᶠ y in 𝓝 (s x).x, conj (P x y) = P x y)
    (hs : ∀ x, |globalP s P x| ≤ V₀)
    (hA : plainCost (Fintype.card ι) p C (max |m| C) ≤ A) :
    let t := fields s P P K
    BoundedTest μ p K V₀ A t.U t.W t.Q t.R t.F₂ := by
  have dp (x : X) := (data.smooth x).differentiableAt (by norm_num)
  have c := tests.regular cut base data.smooth rp dp rp
  exact boundedTest_of_potentials hp hv hk data rp hs c
    (tests.identities data.smooth rp dp rp c) hA

end PCF.ContinuationEstimates.Static.Pressure
