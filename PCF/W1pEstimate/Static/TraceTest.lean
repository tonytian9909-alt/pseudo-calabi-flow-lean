module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
public import Kahler.QuadraticAbsorption
import Mathlib.Tactic.Ring

/-! # The weighted inverse trace test

Cheng–Tian, Lemma 4.1, (4.8)–(4.18).

On a fixed slice, T = tr_φ ω₀, h = λφ + αF and u = exp(-h) T.
The input from Kähler geometry is kept separate from the scalar inequalities.
-/
@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.Static

open Kahler

namespace Trace

/-- Product rule (4.8), curvature inequality (4.9) and Cauchy give (4.11).
L is exp(h) Δu, Q and R are |∇T|² and |∇h|² respectively. -/
theorem pointwise {T n l α C L ΔT ΔF W Q R z : ℝ}
    (ht : 0 < T) (hq : 0 ≤ Q) (hr : 0 ≤ R) (hz : z^2 ≤ Q*R)
    (product : L = (-(l*(n-T)+α*ΔF) + R)*T + ΔT - 2*z)
    (curv : -C*T^2 + Q/T + W - ΔF*T ≤ ΔT) :
    ((l-C)*T-l*n)*T + W - (α+1)*ΔF*T ≤ L := by
  have hy := complete_square ht hr hq (by simpa [mul_comm] using hz)
  linarith only [hy, product, curv]

/-- Coefficients in (4.17), at α = p. We keep the factor n and allow all p > 1. -/
def gradientCost (p : ℝ) : ℝ := ((p+1)*p^2)^2 / (4*(p*(p-1)/4))

/-- The scalar data after Stokes in (4.13)–(4.16).
M = ∫uᵖ T, U = ∫uᵖ, X = ∫uᵖ⁻² |∇u|², Y = ∫uᵖ |∇F|².
J is the signed pairing after the first integration by parts.
A, Z and D come from the positive co-trace form in the second one.
Its contraction with ωφ is (n−1)T in the convention of (4.9).
Hence the term l*(n−1)*U, also zero in complex dimension one. -/
structure Test (p l C n M U Y : ℝ) where
  X : ℝ
  J : ℝ
  A : ℝ
  Z : ℝ
  D : ℝ
  dirichlet : 0 ≤ X
  wedge : 0 ≤ A
  remainder : 0 ≤ D
  first : J^2 ≤ X*Y
  second : Z^2 ≤ A*X
  stokes : p*(p-1)*X ≤ -p*(l-C)*M + p*l*n*U + (p+1)*p^2*J +
    (-A - (p-1)*Z + l*(n-1)*U - l*D)

/-- Absorb both mixed terms with their own positive quadratic form. -/
theorem Test.bound {p l C n M U Y : ℝ} (h : Test p l C n M U Y)
    (hp : 1 < p) (hl : 0 ≤ l) (hY : 0 ≤ Y) :
    p*(l-C)*M ≤ (p*l*n+l*(n-1))*U + gradientCost p*Y := by
  have hp' : 0 < p := by linarith
  have h₁ := gram_young ((p+1)*p^2) (by positivity : 0 < p*(p-1)/4)
    h.dirichlet hY h.first
  have h₂ := gram_young (-(p-1)) zero_lt_one h.wedge h.dirichlet h.second
  have h₃ := mul_nonneg (show 0 ≤ p*(p-1)/4 by positivity) h.dirichlet
  have h₄ := mul_nonneg (show 0 ≤ p-1 by linarith) h.dirichlet
  unfold gradientCost
  linarith only [h₁, h₂, h₃, h₄, h.stokes, mul_nonneg hl h.remainder]

end Trace
end PCF.ContinuationEstimates.Static
