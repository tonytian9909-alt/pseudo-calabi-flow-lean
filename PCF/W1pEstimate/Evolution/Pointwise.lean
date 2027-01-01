module

public import Kahler.WeightedTrace
public import PCF.W1pEstimate.Static.Pointwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Pointwise evolution of the potential gradient and trace

Cheng–Tian, Lemmas 4.10 and 4.12.

Write L = ∂t − Δ_φ, S = n + Δ₀φ, T = tr_φ ω₀. The equations for φ and F
supply Lφ and LF. The product and Bochner rules are hypotheses in a moving
normal frame. These statements do not require any time integration.
-/
@[expose] public section
namespace PCF.ContinuationEstimates.Potential
open Kahler

/-- (4.67), (4.112). H = −lφ + aφ² + bF². X,Y denote the two moving
gradient squares. The curvature bound splits into a trace and a constant. -/
theorem weight_evolution {LH l a b φ F Lφ LF T X Y C D E : ℝ}
    (chain : LH = (2*a*φ-l)*Lφ + 2*b*F*LF - 2*a*X - 2*b*Y)
    (source : (2*a*φ-l)*(Lφ-T) ≤ C)
    (ricci : 2*b*F*LF ≤ D + E*T) (ht : 0 ≤ T) {A : ℝ} (ha : 2*a*φ ≤ A) :
    LH ≤ C+D - (l-A-E)*T - 2*a*X - 2*b*Y := by
  linarith only [chain, source, ricci, mul_le_mul_of_nonneg_right ha ht]

/-- (4.66)–(4.83). G = |∇₀φ|², W = c G^(1/n), A = |∇_φ H|².
The leading gradient from differentiating F cancels in the Bochner bound. -/
theorem gradient_pointwise {G K T S A X Y J W P L LH LG Z C D E R N l b : ℝ}
    (hg : 0 ≤ G) (hk : 2 ≤ K) (ht : 0 ≤ T) (ha : 0 ≤ A) (hx : 0 ≤ X)
    (hy : 0 ≤ Y) (hb : 0 ≤ b) (he : 0 ≤ E) (hr : 0 ≤ R) (hn : 0 ≤ N)
    (prod : L = (LH-A)*(G+K) + LG + Z)
    (weight : LH ≤ C - (l-D)*T - 2*X - 2*b*Y)
    (gain : W ≤ l/2*T + X/2)
    (bochner : LG ≤ P + R*T*G - J - S + 2*N)
    (cross : Z ≤ A*G + J + E*G + b*Y*G + S/2 + A + X)
    (large : D + R ≤ l/4) :
    L ≤ P - S/2 + (G+K)*(C+E+N - l/4*T - X - b*Y - W) := by
  have hk' : 0 ≤ K := by linarith
  have h : 0 ≤ G+K := by positivity
  linarith only [prod, bochner, cross, mul_le_mul_of_nonneg_right weight h,
    mul_le_mul_of_nonneg_right gain h, mul_le_mul_of_nonneg_right large (mul_nonneg ht h),
    mul_nonneg (mul_nonneg hr ht) hk', mul_nonneg he hk', mul_nonneg (mul_nonneg hb hy) hk',
    mul_nonneg hn (show 0 ≤ G+K-2 by linarith),
    mul_nonneg ha (show 0 ≤ K-1 by linarith),
    mul_nonneg hx (show 0 ≤ G+K-2 by linarith)]

/-- (4.111)–(4.120). The ΔF cancellation uses the flow. The completion
of squares is the same lemma as in the three elliptic applications. -/
theorem laplacian_pointwise {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (f : TraceFrame ι E) {L LH ΔS S' ΔP ΔF R C D A l X Y : ℝ}
    (prod : L = (LH-f.gradSq)*f.trace + (S'-ΔS) - 2*f.cross)
    (flow : S' = ΔF + ΔP)
    (weight : LH ≤ C - (l-D)*f.dual - X - Y)
    (curv : -A*f.dual*f.trace + f.third + ΔF - R ≤ ΔS)
    (large : D+A ≤ l/2) :
    L ≤ ΔP + R + f.trace*(C - l/2*f.dual - X - Y) := by
  have h := f.parabolic (source := ΔP + R + A*f.dual*f.trace)
    prod weight (by linarith only [curv, flow])
  linarith only [h, mul_le_mul_of_nonneg_right large (mul_nonneg f.dual_nonneg f.trace_nonneg)]

end PCF.ContinuationEstimates.Potential
