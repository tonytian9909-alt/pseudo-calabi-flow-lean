module

public import PCF.W1pEstimate.Evolution.PressureTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The moving-volume term in Cheng–Tian (4.42)–(4.44)

Only the balance (4.42), the scalar Cauchy–Schwarz bound and an upper
bound on the lower-order curvature term are needed. This step is common
to positive and nonnegative test functions. The estimate holds at u = 0.
-/

@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.Pressure
open MeasureTheory

/-- (4.43) for the sign used in (4.42). Here A = |∇u|² and g = |∇F|². -/
theorem drift_bound {p A g u v : ℝ} (hp : 1 < p) (ha : 0 ≤ A) (hg : 0 ≤ g)
    (hu : 0 ≤ u) (hv : v^2 ≤ A*g) :
    -(p*u^(p-1)*v) ≤ 1/2 * (p*(p-1)*u^(p-2)*A) +
      p*u^(p-1)*(1/(2*(p-1))*g*u) := by
  have hp' : 0 < p-1 := sub_pos.mpr hp
  have hq : 0 < 2*(p-1) := by positivity
  have he : 2*(p-1)*(1/(2*(p-1))) = 1 := mul_div_cancel₀ _ hq.ne'
  have hsq : (u*v)^2 ≤ 4 * ((p-1)/2*A) * (1/(2*(p-1))*g*u^2) := by
    linarith only [mul_le_mul_of_nonneg_left hv (sq_nonneg u),
      congrArg (fun r => r * (A*g*u^2)) he]
  have h := complete_square hsq (by positivity) (by positivity)
  have hpow : u^(p-2)*u = u^(p-1) := by
    rw [← Real.rpow_add_one' hu (by linarith : p-2+1 ≠ 0), show p-2+1 = p-1 by ring]
  rw [← hpow]
  linarith only [mul_nonneg (mul_nonneg (zero_le_one.trans hp.le)
    (Real.rpow_nonneg hu (p-2))) h]

namespace Slice
variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [CompactSpace X] [BorelSpace X]
    (a : Slice X) {p δ C₀ d : ℝ}

def dirichlet (p δ : ℝ) (A : X → ℝ) (x : X) : ℝ :=
  p*(p-1)*(a.u δ x)^(p-2)*A x

/-- (4.44) directly usable by evolution_of_bochner. The balance input is
(4.42) after differentiating the volume and integrating Δ_φ F by parts.
The restriction p ≥ 2 ensures continuity of the Dirichlet integrand. -/
theorem volume_of_balance {z A v L : X → ℝ} (hp : 2 ≤ p)
    (hz : Continuous z) (ha : Continuous A) (hv : Continuous v) (hl : Continuous L)
    (ha' : ∀ x, 0 ≤ A x) (hcs : ∀ x, v x ^ 2 ≤ A x * a.g x)
    (hL : ∀ x, L x ≤ C₀ * a.R x)
    (hd : d + (∫ x, a.dirichlet p δ A x ∂a.μ) ≤
      ∫ x, p*(a.u δ x)^(p-1)*(z x - v x) + (a.u δ x)^p * L x ∂a.μ) :
    d ≤ -(∫ x, a.dirichlet p δ A x ∂a.μ)/2 + C₀ * a.first p δ a.R +
      ∫ x, a.source p δ z x ∂a.μ := by
  have hi {f : X → ℝ} (h : Continuous f) : Integrable f a.μ :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hu := a.contU (δ := δ)
  have hu₀ := hu.rpow_const (p := p) (fun _ => Or.inr (by linarith))
  have hu₁ := hu.rpow_const (p := p-1) (fun _ => Or.inr (by linarith))
  have hu₂ := hu.rpow_const (p := p-2) (fun _ => Or.inr (by linarith))
  have ix := hi (((continuous_const (y := p)).mul hu₁).mul (hz.sub hv) |>.add (hu₀.mul hl))
  have ig : Integrable (a.dirichlet p δ A) a.μ := hi ((continuous_const.mul hu₂).mul ha)
  have ir := (hi (hu₀.mul a.contR)).const_mul C₀
  have isrc : Integrable (a.source p δ z) a.μ :=
    hi ((continuous_const.mul hu₁).mul (hz.add ((continuous_const.mul a.contG).mul hu)))
  have hj := integral_mono ix (((ig.const_mul (1/2)).add ir).add isrc) (fun x => by
    simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, source, dirichlet]
    linarith only [drift_bound (by linarith : 1 < p) (ha' x) (a.g_nonneg x)
      (a.u_nonneg (δ := δ) x) (hcs x), mul_le_mul_of_nonneg_left (hL x)
      (Real.rpow_nonneg (a.u_nonneg (δ := δ) x) p)])
  rw [integral_add' ((ig.const_mul _).add ir) isrc, integral_add' (ig.const_mul _) ir,
    integral_const_mul, integral_const_mul] at hj
  simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply] at hj
  unfold first
  linarith only [hd, hj]

end Slice
end PCF.ContinuationEstimates.Pressure
