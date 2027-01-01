module

public import Kahler.FundamentalPower
public import Kahler.TopFormVolume
import Mathlib.Tactic.Positivity

/-! # Volume of a semipositive form in complex coordinates

The orientation pairs the real and imaginary axes. The factorial is
removed before comparing with the Riemannian and determinant densities.
-/
@[expose] public section
noncomputable section
namespace Kahler
open ComplexCoordinates MeasureTheory MatrixCalculus
open scoped ComplexOrder

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}

/-- Coefficient of ωⁿ/n! in the complex orientation. -/
def fundamentalDensity (G : Matrix ι ι ℂ) : ℝ :=
  evaluateForm (wedgePower (Fintype.card ι) (fundamentalExterior G))
    (complexOrientationBasis (Fintype.equivFin ι)) / ((Fintype.card ι).factorial : ℝ)

theorem fundamentalDensity_eq (pos : A.PosSemidef) :
    fundamentalDensity A = 2 ^ Fintype.card ι * A.det.re := by
  rw [fundamentalDensity, fundamental_wedge_power pos, div_eq_iff (by positivity)]
  ring

theorem fundamentalDensity_eq_riemannian (pos : A.PosDef) :
    fundamentalDensity A = Real.sqrt (realGram (realMetricForm A)).det := by
  rw [fundamentalDensity_eq pos.posSemidef, sqrt_det_realGram pos]

variable [MeasurableSpace X]

/-- Volume relative to the real coordinate measure ν, restricted to U. -/
def fundamentalVolume (ν : Measure X) (U : Set X) (G : X → Matrix ι ι ℂ) : Measure X :=
  weightMeasure (ν.restrict U) (fun y => fundamentalDensity (G y))

theorem fundamentalVolume_eq {ν : Measure X} {U : Set X} {G : X → Matrix ι ι ℂ}
    (pos : ∀ᵐ y ∂ν.restrict U, (G y).PosSemidef) :
    fundamentalVolume ν U G =
      ENNReal.ofReal ((2 : ℝ) ^ Fintype.card ι) • hermitianVolume ν U G := by
  rw [fundamentalVolume, hermitianVolume, weightMeasure, weightMeasure,
    ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  apply withDensity_congr_ae
  filter_upwards [pos] with y hy
  simp only [fundamentalDensity_eq hy, ENNReal.ofReal_mul (by positivity : 0 ≤ (2:ℝ)^Fintype.card ι),
    Pi.smul_apply, smul_eq_mul]

end Kahler
