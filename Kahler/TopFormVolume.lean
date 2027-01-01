module

public import Kahler.WeightedProbability
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Order

/-! # The volume cancellation for canonical-bundle coefficients

For a Hermitian matrix G the squared norm of the coordinate top
covector is det(G⁻¹), whereas the volume density is det(G). We work
in a common Haar normalization. Neither factor needs a global bound.
-/
@[expose] public section
noncomputable section
namespace Kahler
open MeasureTheory Matrix
open scoped ComplexOrder

variable {ι X : Type*} [Fintype ι] [DecidableEq ι]

theorem top_form_cancel {G : Matrix ι ι ℂ} (pos : G.PosDef) :
    G.det.re * (G⁻¹).det.re = 1 := by
  obtain ⟨hp,he⟩ := Complex.pos_iff.mp pos.det_pos
  have real : (G.det.re : ℂ) = G.det := by
    simpa only [← he, Complex.ofReal_zero,zero_mul,add_zero] using Complex.re_add_im G.det
  rw [det_nonsing_inv, Ring.inverse_eq_inv, ← real, ← Complex.ofReal_inv,
    Complex.ofReal_re, Complex.ofReal_re, mul_inv_cancel₀ hp.ne']

variable [MeasurableSpace X]

def hermitianVolume (ν : Measure X) (U : Set X) (G : X → Matrix ι ι ℂ) :=
  weightMeasure (ν.restrict U) (fun x => (G x).det.re)

/-- Here e is either the squared norm of a scalar or that of a (0,1)-form.
The common top covector and the trivial line bundle give the other factors. -/
def topFormEnergy (G : X → Matrix ι ι ℂ) (Ψ e : X → ℝ) (x : X) : ℝ :=
  ((G x)⁻¹).det.re * (e x * Real.exp (-Ψ x))

theorem top_form_integral {ν : Measure X} {U : Set X} {G : X → Matrix ι ι ℂ}
    (meas : AEMeasurable (fun x => (G x).det.re) (ν.restrict U))
    (pos : ∀ᵐ x ∂ν.restrict U, (G x).PosDef) (Ψ e : X → ℝ) :
    (Integrable (topFormEnergy G Ψ e) (hermitianVolume ν U G) ↔
      IntegrableOn (fun x => e x * Real.exp (-Ψ x)) U ν) ∧
    (∫ x, topFormEnergy G Ψ e x ∂hermitianVolume ν U G) =
      ∫ x in U, e x * Real.exp (-Ψ x) ∂ν := by
  have fin : ∀ᵐ x ∂ν.restrict U, ENNReal.ofReal (G x).det.re < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have eq : (fun x => (ENNReal.ofReal (G x).det.re).toReal • topFormEnergy G Ψ e x)
      =ᵐ[ν.restrict U] (fun x => e x * Real.exp (-Ψ x)) := by
    filter_upwards [pos] with x hx
    rw [ENNReal.toReal_ofReal (Complex.pos_iff.mp hx.det_pos).1.le,
      topFormEnergy,smul_eq_mul,← mul_assoc,top_form_cancel hx,one_mul]
  rw [hermitianVolume,weightMeasure,
    integrable_withDensity_iff_integrable_smul₀' meas.ennreal_ofReal fin,
    integral_withDensity_eq_integral_toReal_smul₀ meas.ennreal_ofReal fin]
  exact ⟨integrable_congr eq,integral_congr_ae eq⟩

end Kahler
