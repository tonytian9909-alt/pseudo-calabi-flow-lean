module

public import Kahler.PotentialGreen
public import Kahler.ForwardTrace
public import PCF.W1pEstimate.Static.DriftRegular
public import PCF.W1pEstimate.Static.LaplacianParts
import Mathlib.Tactic.Ring

/-! # The three signed Green tests in Lemmas 4.9 and 4.11

All tests are on a single spatial slice. The background drift receives
one copy of the log density gradient. For the moving pressure gradient
this contribution is absent. Differentiating the signed error never
requires division by the error or a bound on its derivative.
-/

@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.Static.Potential
open Kahler Kahler.PotentialAtlas MeasureTheory Measure
open scoped RealInnerProductSpace

variable {n : ℕ} {κ M E V : Type*} [Fintype κ]
  [MeasurableSpace M] [TopologicalSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
  {μ : Measure M} {ν : Measure V} {s : M → NormalPair (Fin n) E}
  {f u e : M → ℝ} {P A U : M → E → ℂ}
  {a : PotentialAtlas κ μ ν s} {q : M → E → M}

namespace ChartGreen

def val (s : M → NormalPair (Fin n) E) (P : M → E → ℂ) (x : M) := (P x (s x).x).re
def phi (s : M → NormalPair (Fin n) E) := val s fun x => (s x).phi
def logDensity (s : M → NormalPair (Fin n) E) := val s fun x => (s x).F

/-- The two tests differ only in λ and δ. Derive the gradient of
exp(−λφ + φ² + δF²) in any background flux direction. -/
theorem weightAlong (l δ : ℝ)
    (tφ : a.RealTest f (phi s) P (fun x => (s x).phi))
    (tf : a.RealTest f (logDensity s) P (fun x => (s x).F)) :
    let W := fun x => Real.exp (-l*phi s x + phi s x^2 + δ*logDensity s x^2)
    (Flux.background a).Along f 1 W
      (fun x => W x * ((2*phi s x-l)*(s x).normalPairing (s x).phi (P x) +
        2*δ*logDensity s x*(s x).normalPairing (s x).F (P x))) := by
  have p := tφ.backgroundAlong
  have z := tf.backgroundAlong
  have h := ((((Flux.Along.const (-l)).mul p).add (p.mul p)).add
    ((Flux.Along.const δ).mul (z.mul z))).exp
  intro W
  refine h.congr ?_ ?_
  · intro x
    simp only [W, Function.comp_apply, Pi.add_apply, Pi.mul_apply, sq]
  · intro x
    simp only [W, Function.comp_apply, Pi.add_apply, Pi.mul_apply, Pi.zero_apply, sq]
    ring

private theorem normal_comm (r : NormalPair (Fin n) E) (a b : E → ℂ) :
    r.normalPairing a b = r.normalPairing b a :=
  Finset.sum_congr rfl fun _ _ => real_inner_comm _ _

theorem residual_pair (r : NormalPair (Fin n) E) {p a : E → ℂ}
    (hp : DifferentiableAt ℝ p r.x) (ha : DifferentiableAt ℝ a r.x) :
    r.normalPairing r.phi (p-a) = r.normalPairing p r.phi - r.normalPairing a r.phi := by
  rw [normal_comm]
  simp only [NormalPair.normalPairing, r.component_sub hp ha, inner_sub_left,
    Finset.sum_sub_distrib]

private theorem replace_div {lap lap' p : M → ℝ} (h : Green μ u lap p)
    (he : ∀ x, lap x = lap' x) : Green μ u lap' p := by rwa [← funext he]

variable [BorelSpace M] [CompactSpace M] [IsFiniteMeasure μ]
  [BorelSpace V] [FiniteDimensional ℝ V] [IsAddHaarMeasure ν]

/-- (4.48)–(4.54). The last observable is the signed error P − Ṕ. -/
theorem gradientGreen (h : a.Cutoffs q) (b : GradientWeight)
    (t : a.RealTest (phi s) u (fun x => (s x).phi) U)
    (tf : a.RealTest (phi s) (logDensity s) (fun x => (s x).phi) (fun x => (s x).F))
    (tp : a.RealTest (phi s) (val s P) (fun x => (s x).phi) P)
    (ta : a.RealTest (phi s) (val s A) (fun x => (s x).phi) A)
    (dp : ∀ x, DifferentiableAt ℝ (P x) (s x).x)
    (da : ∀ x, DifferentiableAt ℝ (A x) (s x).x) :
    let e := val s P - val s A
    let W := fun x => Real.exp (b.H (phi s x) (logDensity s x))
    Green μ u (fun x => W x * (s x).normalPairing (s x).phi (P x - A x) +
      W x * e x * (Wedge.trace (s x).a - n) +
      W x * e x * (s x).normalPairing (b.exponent (s x) + (s x).F) (s x).phi)
      (fun x => W x * e x * (s x).normalPairing (U x) (s x).phi) := by
  intro e W
  have hw := weightAlong b.lam b.δ t.self tf
  refine replace_div (h.backgroundGreen t tf (hw.mul (tp.backgroundAlong.sub ta.backgroundAlong))) ?_
  intro x
  have hl : (s x).normalLap (s x).phi = Wedge.trace (s x).a - n := by
    have hl := (s x).S_re_eq
    rw [(s x).S_re, Fintype.card_fin] at hl
    rw [hl, add_sub_cancel_left]
  rw [hl, b.background_drift, residual_pair (s x) (dp x) (da x)]
  simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, W, GradientWeight.H,
    e, phi, logDensity, val]
  ring

/-- (4.87). Only the background volume change adds one to 2F. -/
theorem splitGreen (h : a.Cutoffs q) (l : ℝ)
    (t : a.RealTest f u P U)
    (tφ : a.RealTest f (phi s) P (fun x => (s x).phi))
    (tf : a.RealTest f (logDensity s) P (fun x => (s x).F)) :
    let W := fun x => Real.exp (-l*phi s x + phi s x^2 + logDensity s x^2)
    Green μ u (fun x => W x * ((s x).normalLap (P x) +
      (2*phi s x-l)*(s x).normalPairing (s x).phi (P x) +
      (1+2*logDensity s x)*(s x).normalPairing (s x).F (P x)))
      (fun x => W x * (s x).normalPairing (U x) (P x)) := by
  intro W
  have hw := weightAlong l 1 tφ tf
  simp only [one_mul, mul_one] at hw
  refine replace_div (h.backgroundGreen t tf hw) ?_
  intro x
  dsimp only [W]
  ring

/-- (4.95)–(4.99). Differentiate the two terms of the error separately.
The pairing with the smoothing is ordered as in laplacian_grams. -/
theorem pressureGreen (h : a.Cutoffs q)
    (t : a.RealTest (val s P) u P U)
    (ta : a.RealTest (val s P) (val s A) P A) :
    let e := val s P - val s A
    Green μ u (fun x => (s x).movingPairing (P x) (P x) -
      (s x).movingPairing (P x) (A x) + e x * (s x).lap (P x))
      (fun x => e x * (s x).movingPairing (U x) (P x)) := by
  intro e
  refine replace_div (h.movingGreen t (t.self.movingAlong.sub ta.movingAlong)) ?_
  intro x
  have hs : (s x).movingPairing (A x) (P x) = (s x).movingPairing (P x) (A x) := by
    unfold NormalPair.movingPairing Wedge.metric
    exact Finset.sum_congr rfl fun i _ => congrArg ((s x).w i * ·) (real_inner_comm _ _)
  simp only [Pi.sub_apply, e, hs]

end ChartGreen
end PCF.ContinuationEstimates.Static.Potential
