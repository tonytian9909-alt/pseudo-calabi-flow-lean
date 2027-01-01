module

public import Kahler.IntegrationByParts
public import PCF.W1pEstimate.Static.PressureParts

/-! # Integration by parts in the pressure test

Cheng–Tian (4.133)–(4.134) and (4.188)–(4.189).

Both pressure branches use ΔU = W L. Keep W inside the divergence
identity when testing it against a function of U. This works when U
vanishes at critical points of P.
-/
@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.Static.Pressure
open MeasureTheory Kahler

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
  {μ : Measure X} {p α A : ℝ} {U W Q R L G H J : X → ℝ}

/-- The exact Dirichlet term in Stokes.grad, with G = |∇U|².
The coefficient is p−1 because the test has been divided by p. -/
theorem testPair_eq (hp : 2 ≤ p) (cu : Continuous U)
    (green : Green μ U (fun x => W x * L x) G) :
    -testPair μ p U W L = (p-1) * ∫ x, U x ^ (p-2) * G x ∂μ := by
  simpa only [testPair, mul_assoc] using green.power cu hp

variable [CompactSpace X] [OpensMeasurableSpace X] [IsFiniteMeasure μ]

/-- No division by U. Even for 1 < p < 2 the sign follows from the
regularized scalar test, without assuming the singular integral exists. -/
theorem testPair_nonneg (hp : 1 < p) (cu : Continuous U) (cw : Continuous W)
    (cl : Continuous L) (hu : ∀ x, 0 ≤ U x) (hg : ∀ x, 0 ≤ G x)
    (green : Green μ U (fun x => W x * L x) G) : 0 ≤ -testPair μ p U W L := by
  simpa only [testPair, mul_assoc] using green.power_nonneg cu (cw.mul cl) hu hg hp

/-- The pointwise bound is obtained by Bochner.near or Bochner.bounded.
Only Green's formula and nonnegativity of the energy are used for the
integration by parts step. -/
def Stokes.of_green (hp : 1 < p)
    (cu : Continuous U) (cw : Continuous W) (cq : Continuous Q) (cr : Continuous R)
    (cl : Continuous L) (ch : Continuous H) (cj : Continuous J)
    (hw : ∀ x, 0 ≤ W x) (hq : ∀ x, 0 ≤ Q x) (hr : ∀ x, 0 ≤ R x)
    (hh : ∀ x, 0 ≤ H x) (hg : ∀ x, 0 ≤ G x)
    (weight : ∀ x, U x = W x * Q x)
    (pointwise : ∀ x, α * Q x ^ 2 + 3/4 * H x + J x - A * R x * Q x ≤ L x)
    (green : Green μ U (fun x => W x * L x) G) : Stokes μ p α A U W Q R :=
  ⟨L, H, J, cu, cw, cq, cr, cl, ch, cj, hw, hq, hr, hh, weight, pointwise,
    testPair_nonneg hp cu cw cl
      (fun x => (weight x).symm ▸ mul_nonneg (hw x) (hq x)) hg green⟩

end PCF.ContinuationEstimates.Static.Pressure
