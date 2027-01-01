module

public import PCF.W1pEstimate.Evolution.DensityParts
public import PCF.W1pEstimate.Evolution.DensityWedge
import Mathlib.Tactic.Linarith

/-! # The five signed terms of Lemma 4.14

The coefficient in the evolution estimate must be fixed before
smoothing. N is the Poisson cost max(|mean scalar curvature|, Ricci bound).
-/
@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.Pressure.Slice
open MeasureTheory Kahler

variable {p δ B N C : ℝ} {n : ℕ}

def contractionCost (p δ B N : ℝ) (n : ℕ) :=
  max (wedgeCost p n) (max (p*(p-1)*Real.exp (δ*B^2)*N^2)
    (max (4*p*δ*B*N) (p*Real.exp (δ*B^2)*n*N^2)))

theorem contractionCost_nonneg (hp : 2 ≤ p) : 0 ≤ contractionCost p δ B N n :=
  (wedgeCost_nonneg hp).trans (le_max_left _ _)

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [CompactSpace X] [BorelSpace X]
  (a : Slice X) {D L S H G J W M₁ M₃ : X → ℝ}

/-- The two Green formulas supply the signs, and pointwise estimates
control the pairings in both directions. -/
def contractions_of_green (hp : 2 ≤ p) (hδ : 0 ≤ δ) (hf : ∀ x, |a.F x| ≤ B)
    (cd : Continuous D) (cl : Continuous L) (cs : Continuous S)
    (ch : Continuous H) (cg : Continuous G) (cj : Continuous J)
    (cw : Continuous W) (c₁ : Continuous M₁) (c₃ : Continuous M₃)
    (hg : ∀ x, 0 ≤ G x) (hh : ∀ x, 0 ≤ H x)
    (hd : ∀ x, |D x| ≤ N*a.R x) (hl : ∀ x, L x^2 ≤ n*H x)
    (hj : ∀ x, J x^2 ≤ G x*a.g x)
    (h₁ : ∀ x, M₁ x^2 ≤ a.g x^2 * G x * a.Q x)
    (h₃ : ∀ x, M₃ x^2 ≤ 2*(n+1:ℝ) * H x * a.g x * a.Q x)
    (flux : a.densityFlux δ D L S J)
    (mixed : Static.Pressure.Signed.mixedFlux a.μ (a.u δ)
      (fun x => Real.exp (δ * a.F x^2)) (-W) M₁ 0 M₃)
    (cost : contractionCost p δ B N n ≤ C) :
    a.Contractions p δ C (∫ x, a.dirichlet p δ G x ∂a.μ)
      (a.tested p δ H) (a.tested p δ W) (2*a.tested p δ S) := by
  simp only [contractionCost, max_le_iff, wedgeCost_le] at cost
  obtain ⟨⟨h₁', h₃'⟩, hgrad, hweight, hlap⟩ := cost
  have hb : 0 ≤ p := by linarith
  refine ⟨_, _, _, _, _, ?_, ?_, a.integration hp cd cl cs flux,
    a.integrationWedge hp cw c₃ mixed,
    a.gradPart_sq hp hδ hf cd cj cg hg hd hj hgrad,
    a.weightPart_abs hp hδ hf hd hweight,
    a.lapPart_sq hp hδ hf cd cl ch hh hd hl hlap (Nat.cast_nonneg n),
    a.wedgeGrad_sq hp cg hg c₁ h₁ h₁', a.wedgeHess_sq hp ch hh c₃ h₃ h₃'⟩
  · exact integral_nonneg fun x => mul_nonneg (mul_nonneg
      (mul_nonneg hb (by linarith)) (Real.rpow_nonneg (a.u_nonneg x) _)) (hg x)
  · exact integral_nonneg fun x => mul_nonneg (mul_nonneg
      (mul_nonneg hb (Real.rpow_nonneg (a.u_nonneg x) _)) (Real.exp_pos _).le) (hh x)

end PCF.ContinuationEstimates.Pressure.Slice
