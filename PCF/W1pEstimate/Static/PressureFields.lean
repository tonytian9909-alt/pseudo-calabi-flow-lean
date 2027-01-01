module

public import PCF.W1pEstimate.Static.PressureGreen
public import PCF.W1pEstimate.Static.Pressure
import Mathlib.Tactic.Linarith

/-! # Pressure tests computed from potentials on each normal frame

No derivative of the assignment x ↦ s x is taken. All derivatives are
local in the chart at x. The moving metric is the normal member, so the
density function in the chart is `reverseLogDensity`.
-/
@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.Static.Pressure
open Kahler MeasureTheory
open scoped Topology ComplexOrder ComplexConjugate RealInnerProductSpace

variable {ι E X : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : X → NormalPair ι E) (P Z : X → E → ℂ) (K : ℝ)

def fields : Fields X :=
  let z := fun x => (Z x (s x).x).re
  let q := fun x => ((s x).normSq (P x) (s x).x).re
  let u := fun x => (s x).weightedNorm K (Z x) (P x)
  let f := fun x => (s x).reverseLogDensity
  { U := weighted K z q
    W := weight K z
    Q := q
    R := fun x => 1 + Wedge.trace (s x).a
    Z := z
    F₂ := fun x => ((s x).normSq (f x) (s x).x).re
    G := fun x => ((s x).normSq (u x) (s x).x).re
    L := fun x => (s x).normalLap (u x) / weight K z x
    H := fun x => (s x).mixedEnergy (P x)
    J := fun x => remainderAt (s x) (P x)
    D := fun x => (s x).normalLap (P x)
    ΔF := fun x => (s x).normalLap (f x)
    uP := fun x => (s x).normalPairing (u x) (P x)
    zP := fun x => (s x).normalPairing (Z x) (P x)
    uF := fun x => (s x).normalPairing (u x) (f x)
    pD := fun x => (s x).normalPairing (P x) ((s x).complexLap (P x))
    T := fun x => mixedTrace (s x) (P x) (f x)
    M₁ := fun x => mixedAlong (s x) (P x) (u x) (f x)
    M₂ := fun x => 2*K*z x * mixedAlong (s x) (P x) (Z x) (f x)
    M₃ := fun x => mixedHessian (s x) (P x) (f x) }

variable {s P Z K} {a : X → E → ℂ} {p S V C m C₁ C₂ r A B D : ℝ}

/-- Common geometric inputs. The same Ricci bounds control the
Bochner error and the Laplacian in the pressure equation. -/
structure PoissonData (s : X → NormalPair ι E) (P : X → E → ℂ) (C m : ℝ) : Prop where
  nonneg : 0 ≤ C
  smooth : ∀ x, ContDiffAt ℝ 3 (P x) (s x).x
  equation : ∀ x, (s x).normalLap (P x) = m - ((s x).ricci (s x).g).trace.re
  lower : ∀ x, ((s x).ricci (s x).g + (C:ℂ) • (s x).g (s x).x).PosSemidef
  upper : ∀ x, ((C:ℂ) • (s x).g (s x).x - (s x).ricci (s x).g).PosSemidef

/-- These are bounds in the reference metric before changing frames. -/
structure ApproximationData (s : X → NormalPair ι E) (a : X → E → ℂ) (C₁ C₂ r : ℝ) : Prop where
  nonneg : 0 ≤ C₂
  smooth : ∀ x, ContDiffAt ℝ 2 (a x) (s x).x
  gradient : ∀ x, Wedge.metric (s x).w (fun i => (s x).component (a x) i (s x).x)
    (fun i => (s x).component (a x) i (s x).x) ≤ (C₁/r)^2
  lower : ∀ x, (ComplexHessian.gram (s x).X (s x).Y (a x) (s x).x +
    ((C₂/r^2 : ℝ):ℂ) • (s x).g (s x).x).PosSemidef
  upper : ∀ x, (((C₂/r^2 : ℝ):ℂ) • (s x).g (s x).x -
    ComplexHessian.gram (s x).X (s x).Y (a x) (s x).x).PosSemidef

/-- Minimal derivative bounds after changing coordinates. The function
may be produced either by a full form bound or by estimating only the
diagonal entries in a moving normal frame. -/
structure ApproximationBounds (s : X → NormalPair ι E) (a : X → E → ℂ) (C₁ C₂ r : ℝ) : Prop where
  smooth : ∀ x, ContDiffAt ℝ 2 (a x) (s x).x
  bounds : ∀ x, ((s x).normSq (a x) (s x).x).re ≤ (C₁/r)^2 * (1 + Wedge.trace (s x).a) ∧
    |(s x).normalLap (a x)| ≤ C₂/r^2 * (1 + Wedge.trace (s x).a)

theorem PoissonData.lap (d : PoissonData s P C m) (x : X) :
    |(s x).normalLap (P x)| ≤ max |m| C * (1 + Wedge.trace (s x).a) :=
  poisson_bound (s x) (d.equation x) (d.lower x) (d.upper x)

theorem ApproximationData.bounds (d : ApproximationData s a C₁ C₂ r) (x : X) :
    ((s x).normSq (a x) (s x).x).re ≤ (C₁/r)^2 * (1 + Wedge.trace (s x).a) ∧
    |(s x).normalLap (a x)| ≤ C₂/r^2 * (1 + Wedge.trace (s x).a) :=
  mollifier_bounds (s x) d.nonneg (d.gradient x) (d.lower x) (d.upper x)

theorem ApproximationData.toBounds (d : ApproximationData s a C₁ C₂ r) :
    ApproximationBounds s a C₁ C₂ r := ⟨d.smooth, d.bounds⟩

private theorem fields_bounds {α cost Θ : ℝ} (d : PoissonData s P C m)
    (hz : ∀ x, |(Z x (s x).x).re| ≤ S)
    (bochner : let t := fields s P Z K
      ∀ x, α * t.Q x ^ 2 + 3/4 * t.H x + t.J x - cost * t.R x * t.Q x ≤ t.L x)
    (mixed : let t := fields s P Z K
      ∀ x, MixedBounds (Fintype.card ι) Θ (t.Q x) (t.G x) (t.R x) (t.H x) (t.F₂ x)
        (t.M₁ x) (t.M₂ x) (t.M₃ x)) :
    (fields s P Z K).Bounds (Fintype.card ι) α cost S (max |m| C) Θ :=
  ⟨fun _ => (Real.exp_pos _).le, fun x => (s x).normSq_nonneg _,
    fun x => add_nonneg zero_le_one (s x).referenceTrace_nonneg,
    fun x => (s x).mixedEnergy_nonneg _, fun x => (s x).normSq_nonneg _,
    fun x => (s x).normSq_nonneg _, hz, d.lap, fun _ => rfl, bochner,
    fun x => remainderAt_eq (s x) (P x), fun x => (s x).normalPairing_gram _ _,
    fun x => (s x).normalPairing_gram _ _, mixed⟩

theorem PoissonData.bounded (d : PoissonData s P C m)
    (rp : ∀ x, ∀ᶠ y in 𝓝 (s x).x, conj (P x y) = P x y)
    (hv : ∀ x, |(P x (s x).x).re| ≤ V) (hk : 0 ≤ K) :
    (fields s P P K).Bounds (Fintype.card ι) (2*K - 16*K^2*V^2)
      (C + 2*K*V*(max |m| C)) V (max |m| C) 0 := by
  refine fields_bounds d hv ?_ ?_
  · exact fun x => bounded_of_potentials (s x) (d.smooth x) (rp x) d.nonneg (d.lower x)
      hk (hv x) (d.lap x)
  · exact fun x => MixedBounds.bounded (s x) ((d.smooth x).of_le (by norm_num))
      ((s x).weightedNorm K (P x) (P x)) (s x).reverseLogDensity

theorem PoissonData.near (d : PoissonData s P C m) (a₀ : ApproximationBounds s a C₁ C₂ r)
    (rz : ∀ x, ∀ᶠ y in 𝓝 (s x).x, conj ((P-a) x y) = (P-a) x y)
    (hs : ∀ x, |((P-a) x (s x).x).re| ≤ S) (hk : 0 ≤ K) (hsmall : K*S^2 ≤ 1/16) :
    (fields s P (P-a) K).Bounds (Fintype.card ι) (3*K/2 - 16*K^2*S^2)
      (C + 6*K*(C₁/r)^2 + 2*K*S*(max |m| C + C₂/r^2)) S (max |m| C)
      (K^2*S^2*(C₁/r)^2) := by
  refine fields_bounds d hs ?_ ?_
  · exact fun x => near_of_potentials (s x) (d.smooth x) (a₀.smooth x) (rz x) d.nonneg
      (d.lower x) hk (hs x) hsmall (d.lap x) (a₀.bounds x).1 (a₀.bounds x).2
  · exact fun x => MixedBounds.near (s x) ((d.smooth x).of_le (by norm_num))
      ((a₀.smooth x).differentiableAt (by norm_num))
      ((s x).weightedNorm K ((P-a) x) (P x)) (s x).reverseLogDensity (hs x) (a₀.bounds x).1

theorem ApproximationBounds.pair (d : PoissonData s P C m) (a₀ : ApproximationBounds s a C₁ C₂ r)
    (x : X) :
    let t := fields s P (P-a) K
    (t.Q x - t.zP x)^2 ≤ t.Q x * ((C₁/r)^2*t.R x) := by
  have h : (s x).normalPairing ((P-a) x) (P x) =
      ((s x).normSq (P x) (s x).x).re - (s x).normalPairing (a x) (P x) := by
    rw [← (s x).normalPairing_self]
    simp only [Pi.sub_apply, NormalPair.normalPairing,
      (s x).component_sub ((d.smooth x).differentiableAt (by norm_num))
        ((a₀.smooth x).differentiableAt (by norm_num)), inner_sub_left,
      Finset.sum_sub_distrib]
  dsimp only [fields]
  rw [h, sub_sub_cancel, mul_comm]
  exact ((s x).normalPairing_gram (a x) (P x)).trans
    (mul_le_mul_of_nonneg_right (a₀.bounds x).1 ((s x).normSq_nonneg _))

variable [TopologicalSpace X] [MeasurableSpace X] [CompactSpace X] [BorelSpace X]
  {μ : Measure X} [IsFiniteMeasure μ]

theorem boundedTest_of_potentials (hp : 2 ≤ p) (hv : 0 ≤ V) (hk : 0 ≤ K)
    (d : PoissonData s P C m)
    (rp : ∀ x, ∀ᶠ y in 𝓝 (s x).x, conj (P x y) = P x y)
    (hs : ∀ x, |(P x (s x).x).re| ≤ V)
    (c : (fields s P P K).Regular) (g : (fields s P P K).Identities μ K)
    (hA : plainCost (Fintype.card ι) p C (max |m| C) ≤ A) :
    let t := fields s P P K
    BoundedTest μ p K V A t.U t.W t.Q t.R t.F₂ :=
  Fields.bounded hp hk hv (d.nonneg.trans (le_max_right _ _)) c g
    (d.bounded rp hs hk) (funext fun x => (s x).normalPairing_self _) hA

theorem nearTest_of_potentials (hp : 2 ≤ p) (hk : 0 ≤ K) (hD : 0 ≤ D)
    (d : PoissonData s P C m) (a₀ : ApproximationBounds s a C₁ C₂ r)
    (rz : ∀ x, ∀ᶠ y in 𝓝 (s x).x, conj ((P-a) x y) = (P-a) x y)
    (hs : ∀ x, |((P-a) x (s x).x).re| ≤ S) (hsmall : K*S^2 ≤ 1/16)
    (c : (fields s P (P-a) K).Regular) (g : (fields s P (P-a) K).Identities μ K)
    (hA : nearCost p K S C (max |m| C) ((C₁/r)^2) (C₂/r^2) ≤ A)
    (hB : densityCost (Fintype.card ι) p ≤ B) :
    let t := fields s P (P-a) K
    NearTest μ p K S A B D t.U t.W t.Q t.R t.F₂ :=
  Fields.near hp hk (d.nonneg.trans (le_max_right _ _)) (sq_nonneg _) hD c g
    (d.near a₀ rz hs hk hsmall) (a₀.pair d) hA hB

/-- The weighted estimate on one slice. No D loss is necessary. -/
theorem near_moment (hp : 2 ≤ p) (hk : 2 ≤ K) (hS : 0 ≤ S) (hsmall : S ≤ 2*tolerance K 0)
    (d : PoissonData s P C m) (a₀ : ApproximationBounds s a C₁ C₂ r)
    (rz : ∀ x, ∀ᶠ y in 𝓝 (s x).x, conj ((P-a) x y) = (P-a) x y)
    (hs : ∀ x, |((P-a) x (s x).x).re| ≤ S)
    (c : (fields s P (P-a) K).Regular) (g : (fields s P (P-a) K).Identities μ K) :
    let t := fields s P (P-a) K
    let A := nearCost p K S C (max |m| C) ((C₁/r)^2) (C₂/r^2)
    let B := densityCost (Fintype.card ι) p
    K * moment μ (p+1) t.Q ≤ 4 * cost p (3*A) (1/8) * moment μ (p+1) t.R +
      4 * cost p (2*B) (1/8) * moment μ (p+1) t.F₂ := by
  have h := (tolerance_spec hk (le_refl 0) hS hsmall).2
  have e := d.near a₀ rz hs (by linarith : 0 ≤ K) h
  have test := nearTest_of_potentials hp (by linarith : 0 ≤ K) (le_refl 0) d a₀ rz hs h c g
    le_rfl le_rfl
  refine near_estimate (by linarith) hk (le_refl 0) ?_ ?_ hS hsmall
    c.cz c.cq c.cr c.cf e.hz e.hq e.hr e.hf test
  · exact le_trans (by positivity) (nearCost_spec le_rfl).weight
  · exact le_trans (by norm_num) (densityCost_spec hp le_rfl).lower

/-- The bounded estimate is independent of smallness of F. -/
theorem bounded_moment (hp : 2 ≤ p) (hv : 0 ≤ V)
    (d : PoissonData s P C m) (rp : ∀ x, ∀ᶠ y in 𝓝 (s x).x, conj (P x y) = P x y)
    (hs : ∀ x, |(P x (s x).x).re| ≤ V)
    (c : (fields s P P (smallWeight V)).Regular)
    (g : (fields s P P (smallWeight V)).Identities μ (smallWeight V)) :
    let t := fields s P P (smallWeight V)
    let A := plainCost (Fintype.card ι) p C (max |m| C)
    moment μ (p+1) t.Q ≤ boundedCost p V A *
      (moment μ (p+1) t.R + moment μ (p+1) t.F₂) := by
  have e := d.bounded rp hs (smallWeight_pos V).le
  have test := boundedTest_of_potentials hp hv (smallWeight_pos V).le d rp hs c g le_rfl
  exact of_bounded (by linarith) (d.nonneg.trans (plainCost_spec le_rfl).ricci)
    c.cz c.cq c.cr c.cf e.hz e.hq e.hr e.hf test

end PCF.ContinuationEstimates.Static.Pressure
