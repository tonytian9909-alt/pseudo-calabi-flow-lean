module

public import Kahler.RiemannianAverage
public import Kahler.Pluripotential.ContactRebase
public import Kahler.ExponentialIntegrability
public import Kahler.DetPencil
public import Kahler.TraceOrder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Polarizing the top power in geometric volume units

In complex dimension n use ωⁿ = n! dV_g. The mixed top form with one
slot u and n-1 slots cb is the first variation of (cb + t u)ⁿ divided
by n. Only after taking this coefficient do we integrate.
-/
@[expose] public section
noncomputable section
namespace Kahler
open MeasureTheory Set
open scoped ComplexOrder ENNReal

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι]

/-- Vary one slot in a scaled background, relative to the unscaled
determinant. Only the base matrix has a positivity hypothesis. -/
theorem MatrixCalculus.scaled_pencil (B A : Matrix ι ι ℂ) (h : 0 < B.det)
    {c : ℝ} (hc : 0 < c) :
    HasDerivAt (fun t : ℝ => ((c : ℂ) • B + t • A).det.re / B.det.re)
      (c ^ Fintype.card ι * c⁻¹ * (B⁻¹ * A).trace.re) 0 := by
  have eq (t : ℝ) : (c : ℂ) • B + t • A =
      (c : ℂ) • (B + t • (c⁻¹ • A)) := by
    rw [smul_add, smul_comm (c : ℂ) t]
    congr 2
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul, Complex.ofReal_inv]
    field_simp
  have der := ((det_pencil_deriv B (c⁻¹ • A) h).const_mul (c ^ Fintype.card ι)).div_const B.det.re
  simp_rw [eq, Matrix.det_smul, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  rw [Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul] at der
  convert der using 1
  have pos := (Complex.pos_iff.mp h).1
  field_simp

namespace ComplexCover.Potential
variable [TopologicalSpace X]
  {a : ComplexCover ι κ X} (b : a.Potential)

/-- Polarization in the chosen chart divided by the original density. -/
def mixedCoefficient (u : a.Potential) (c : ℝ) (x : X) : ℝ :=
  deriv (fun t : ℝ => b.detRatio
    (fun i y => (c : ℂ) • b.metric i y + t • u.metric i y) x) 0 / Fintype.card ι

theorem mixedCoefficient_eq (u : a.Potential) {c : ℝ} (hc : 0 < c) (x : X) :
    b.mixedCoefficient u c x = c ^ Fintype.card ι * c⁻¹ *
      Wedge.trace (u.frame b x).w / Fintype.card ι := by
  unfold mixedCoefficient detRatio
  rw [(MatrixCalculus.scaled_pencil _ _ (b.metric_det_pos (a.point_mem x)) hc).deriv,
    ← u.frame_T_center b x, u.frame_T_re]

variable [MeasurableSpace X] [BorelSpace X] [Fintype κ]

def topPower : Measure X :=
  (Nat.factorial (Fintype.card ι) : ℝ≥0∞) • b.riemannianVolume

def topMass : ℝ := b.topPower.real univ

def mixedIntegral (u : a.Potential) (c : ℝ) : ℝ :=
  ∫ x, b.mixedCoefficient u c x ∂b.topPower

def unitScale := volumeScale (Fintype.card ι) b.topMass

theorem topMass_eq : b.topMass = (Nat.factorial (Fintype.card ι) : ℝ) *
    b.riemannianVolume.real univ := by
  rw [topMass, topPower, measureReal_ennreal_smul_apply, ENNReal.toReal_natCast]

variable [CompactSpace X] [Nonempty X]

theorem topMass_pos : 0 < b.topMass := by
  rw [b.topMass_eq]
  exact mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) b.riemannianVolume_real_pos

theorem integral_topPower (f : X → ℝ) :
    (∫ x, f x ∂b.topPower) = b.topMass * ∫ x, f x ∂b.riemannianProbability := by
  rw [topPower, integral_smul_measure, smul_eq_mul, ENNReal.toReal_natCast,
    b.topMass_eq, b.integral_riemannianProbability, mul_assoc,
    mul_div_cancel₀ _ b.riemannianVolume_real_pos.ne']

theorem unitScale_pos : 0 < b.unitScale := volumeScale_pos _ b.topMass_pos

theorem unitScale_mass (hn : 0 < Fintype.card ι) :
    b.unitScale ^ Fintype.card ι * b.topMass = 1 :=
  volumeScale_unit hn b.topMass_pos

/-- The factor I_ω in a unit background equals the normalized trace
average times the inverse scale of the background. -/
theorem mixedIntegral_unit (u : a.Potential) (hn : 0 < Fintype.card ι) :
    b.mixedIntegral u b.unitScale = b.unitScale⁻¹ *
      ((∫ x, Wedge.trace (u.frame b x).w ∂b.riemannianProbability) / (Fintype.card ι : ℝ)) := by
  rw [mixedIntegral, b.integral_topPower]
  simp_rw [b.mixedCoefficient_eq u b.unitScale_pos]
  rw [integral_div, integral_const_mul]
  calc
    _ = (b.unitScale ^ Fintype.card ι * b.topMass) * (b.unitScale⁻¹ *
        ((∫ x, Wedge.trace (u.frame b x).w ∂b.riemannianProbability) / (Fintype.card ι : ℝ))) := by ring
    _ = _ := by rw [b.unitScale_mass hn, one_mul]

end ComplexCover.Potential
end Kahler
