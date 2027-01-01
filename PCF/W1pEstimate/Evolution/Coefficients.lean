module

public import PCF.W1pEstimate.Static.GradientWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Uniform constants for the potential estimates in Cheng–Tian §4.1

Use ε = 1 in the F pairing, p ≥ 2. Spend one unit of pressure energy
on the φ pairing. Its other term goes into the gradient moment of 4.9.
-/
@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.Potential

/-- Lemma 4.9 uses its own weight, fixed before the tolerance. D
compares the drift energy of F+H with the available gradient energies.
C₃/r is the price of smoothing in this estimate only. -/
structure GradientData where
  δ : ℝ
  D : ℝ
  C₃ : ℝ
  A : ℝ
  c : ℝ
  factor : ℝ
  positive : 0 < δ
  drift : 0 ≤ D
  smoothing : 0 ≤ C₃
  linear : 0 ≤ A
  damping : 0 < c
  unweight : 0 ≤ factor

/-- Choose the Lemma 4.9 constants. C bounds r |∇₀Ṕ| and A₀ bounds
the linear contribution from the pointwise test and volume derivative
before changing G to u. Both must be supplied uniformly in the slice.
K is the additive shift in u, independent of the pressure test's K. -/
def GradientData.of_bounds (b : Static.Potential.GradientWeight)
    (n m K C A₀ : ℝ) (hk : 2 ≤ K) (hc : 0 ≤ C) (ha : 0 ≤ A₀) : GradientData where
  δ := b.δ
  D := b.D
  C₃ := b.smoothing C
  A := A₀ + b.gain n * K^(n⁻¹)
  c := b.damping n
  factor := b.factor m
  positive := b.δ_pos
  drift := b.drift_nonneg
  smoothing := by unfold Static.Potential.GradientWeight.smoothing; positivity
  linear := add_nonneg ha (mul_nonneg (b.gain_pos n).le (Real.rpow_nonneg (by linarith) _))
  damping := b.damping_pos n
  unweight := by unfold Static.Potential.GradientWeight.factor; positivity

/-- Fixed before the modulus. Fcoef bounds |1 + 2δ₁F|. The lower bound
on λ is from the pointwise calculation (4.120). -/
structure TraceData where
  ric : ℝ
  Fcoef : ℝ
  C₇ : ℝ
  C₈ : ℝ
  lower : ℝ
  curvature : 0 ≤ ric
  density : 0 ≤ Fcoef
  smoothing : 0 ≤ C₇
  pressure : 0 ≤ C₈

namespace TraceData
variable (z : TraceData) {p S r : ℝ}

/-- Lemma 4.11 uses H = −λφ + φ² + F², independently of the
weight chosen in 4.9. R bounds the curvature loss in (4.111).
With D = 2 A + 2 B ric the lower bound exactly ensures D+R ≤ λ/2. -/
def of_bounds (b : Static.Potential.GradientWeight) (R : ℝ) {C₇ C₈ : ℝ}
    (h₇ : 0 ≤ C₇) (h₈ : 0 ≤ C₈) : TraceData where
  ric := b.ric
  Fcoef := 1+2*b.B
  C₇ := C₇
  C₈ := C₈
  lower := 2*(2*b.A + 2*b.B*b.ric + R)
  curvature := b.ricci
  density := by linarith [b.density]
  smoothing := h₇
  pressure := h₈

def C₆ (p : ℝ) := z.Fcoef^2/1 + 4*(p-1) + 1
def loss (p S r : ℝ) := 2*z.C₆ p*(z.C₇/r)^2 + 4*z.C₆ p*z.C₈*S
def lam (p S r : ℝ) := max z.lower (2*(z.ric + z.loss p S r + 1))

theorem C₆_pos (hp : 1 < p) : 0 < z.C₆ p := by
  have := sub_pos.mpr hp
  unfold C₆
  positivity

theorem lam_lower (p S r : ℝ) : z.lower ≤ z.lam p S r := le_max_left _ _

/-- Reserve the inverse trace loss for the pointwise computation (4.120). -/
theorem pointwise_reserve (b : Static.Potential.GradientWeight) (R : ℝ) {C₇ C₈ : ℝ}
    (h₇ : 0 ≤ C₇) (h₈ : 0 ≤ C₈) (p S r : ℝ) :
    (2*b.A + 2*b.B*b.ric) + R ≤ (of_bounds b R h₇ h₈).lam p S r / 2 := by
  have h := (of_bounds b R h₇ h₈).lam_lower p S r
  change 2*(2*b.A + 2*b.B*b.ric + R) ≤ _ at h
  linarith only [h]

/-- The reserve is at least one unit, regardless of C₇/r. -/
theorem reserve (p S r : ℝ) : 1 + z.loss p S r ≤ z.lam p S r / 2 - z.ric := by
  unfold lam
  linarith only [le_max_right z.lower (2*(z.ric + z.loss p S r + 1))]

theorem lam_pos (hp : 1 < p) (hs : 0 ≤ S) (r : ℝ) : 0 < z.lam p S r := by
  have := z.C₆_pos hp
  have := z.pressure
  have hl : 0 ≤ z.loss p S r := by unfold loss; positivity
  linarith only [z.reserve p S r, z.curvature, hl]

end TraceData

/-- Chosen after λ. M converts the trace to the higher moment in (4.104),
K pays for the ∇φ pairing. Neither enters the choice of λ. -/
structure Coefficients where
  M : ℝ
  K : ℝ
  A₀ : ℝ
  conversion : 0 < M
  drift : 0 ≤ K

namespace Coefficients
variable (k : Coefficients)

def c := k.M⁻¹
def A (loss : ℝ) := max 0 (k.A₀ + k.K + 1 + loss)

theorem damping : 0 < k.c := inv_pos.mpr k.conversion
theorem linear (loss : ℝ) : 0 ≤ k.A loss := le_max_left _ _
theorem unit : k.c * k.M = 1 := inv_mul_cancel₀ k.conversion.ne'

end Coefficients
end PCF.ContinuationEstimates.Potential
