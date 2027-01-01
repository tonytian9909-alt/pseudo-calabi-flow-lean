module

public import Kahler.QuadraticWeight

/-! # The spatial exponent for the forward trace

The choice δ = 1 leaves the trace parameter ℓ independent of the
coefficient used in the potential gradient estimate.
-/
@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.Potential.Forward
open Kahler Filter
open scoped Topology ComplexConjugate

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (s : NormalPair (Fin n) E) (l : ℝ)

def H (φ F : ℝ) := -l*φ + φ^2 + F^2

def exponent (y : E) : ℂ :=
  ((-l : ℝ) : ℂ)*s.phi y + s.phi y*s.phi y + s.F y*s.F y

private theorem exponent_eq : exponent s l = QuadraticWeight.exponent s l 1 := by
  funext y
  simp only [exponent, QuadraticWeight.exponent, Complex.ofReal_one, one_mul]

theorem smooth_exponent : ContDiffAt ℝ 2 (exponent s l) s.x := by
  rw [exponent_eq]
  exact QuadraticWeight.smooth_exponent s l 1

theorem real_exponent : ∀ᶠ y in 𝓝 s.x, conj (exponent s l y) = exponent s l y := by
  rw [exponent_eq]
  exact QuadraticWeight.real_exponent s l 1

theorem exponent_re : (exponent s l s.x).re = H l (s.phi s.x).re (s.F s.x).re := by
  rw [exponent_eq, QuadraticWeight.exponent_re, one_mul, H]

theorem lap_exponent :
    s.lap (exponent s l) =
      (2*(s.phi s.x).re-l)*(n - Wedge.trace s.w) + 2*(s.F s.x).re*s.lap s.F +
      2*s.movingPairing s.phi s.phi + 2*s.movingPairing s.F s.F := by
  rw [exponent_eq, QuadraticWeight.lap_exponent, Fintype.card_fin, mul_one]

end PCF.ContinuationEstimates.Potential.Forward
