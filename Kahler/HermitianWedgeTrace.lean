module

public import Kahler.MixedWedgePower
public import Kahler.UnitTopPower
import Kahler.PositiveFamily
import Mathlib.Tactic.Positivity

/-! # Mixed exterior products in a signed Hermitian direction

Ricci forms can have either sign. Positivity of the background gives
the volume formula on a neighbourhood of zero along the pencil.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCoordinates
open Filter MatrixCalculus
open scoped ComplexOrder Topology

variable {ι : Type*} [Fintype ι]

theorem fundamentalExterior_pencil (B A : Matrix ι ι ℂ) (t : ℝ) :
    fundamentalExterior (B + t • A) =
      fundamentalExterior B + t • fundamentalExterior A := by
  unfold fundamentalExterior
  rw [← map_smul, ← map_add]
  exact congrArg formEquiv (by
    change (fundamentalCLM (B + t • A)).toAlternatingMap = _
    rw [map_add, map_smul]
    rfl)

/-- Ratio of ω_A ∧ ω_B^(n−1) to ω_B^n, using any enumeration of the
complex axes for both evaluations. No factorial divides the mixed form. -/
def mixedWedgeRatio {n : ℕ} (e : ι ≃ Fin n) (B A : Matrix ι ι ℂ) : ℝ :=
  evaluateForm (mixedWedgePower n (fundamentalExterior B) (fundamentalExterior A))
      (complexOrientationBasis e) /
    evaluateForm (wedgePower n (fundamentalExterior B)) (complexOrientationBasis e)

variable [DecidableEq ι] {B A : Matrix ι ι ℂ}

/-- The single mixed factor need only be Hermitian. Both exterior
products use the same orientation, with no factorial normalization.
Writing the dimension on the left avoids division and includes dimension zero. -/
theorem mixedWedgeRatio_eq_trace_of_hermitian {n : ℕ} (e : ι ≃ Fin n)
    (hb : B.PosDef) (ha : A.IsHermitian) :
    (n : ℝ) * mixedWedgeRatio e B A = (B⁻¹ * A).trace.re := by
  have pos : ∀ᶠ t in 𝓝 (0 : ℝ), (B + t • A).PosDef :=
    eventually_posDef (continuousAt_const.add (continuousAt_id.smul continuousAt_const))
      (Eventually.of_forall fun t => hb.isHermitian.add (ha.smul (star_trivial t)))
      (by simpa using hb)
  let frame := complexOrientationBasis e
  let D := evaluateForm (wedgePower n (fundamentalExterior B)) frame
  have eq : (fun t : ℝ => (B + t • A).det.re / B.det.re) =ᶠ[𝓝 0]
      fun t => evaluateForm (wedgePower n (fundamentalExterior B + t • fundamentalExterior A))
        frame / D := by
    filter_upwards [pos] with t ht
    rw [← fundamentalExterior_pencil]
    unfold D frame
    rw [fundamental_wedge_power ht.posSemidef, fundamental_wedge_power hb.posSemidef,
      mul_div_mul_left _ _ (by positivity)]
  have wedge := (hasDerivAt_evaluate_wedgePower n (fundamentalExterior B)
    (fundamentalExterior A) frame).div_const D
  have det := (det_pencil_deriv B A hb.det_pos).div_const B.det.re
  have h := (wedge.congr_of_eventuallyEq eq).unique det
  rw [mul_div_assoc, mul_div_cancel_left₀ _ (Complex.pos_iff.mp hb.det_pos).1.ne'] at h
  exact h

end Kahler.ComplexCoordinates
