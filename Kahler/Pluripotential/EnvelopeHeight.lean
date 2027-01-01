module

public import Kahler.Pluripotential.ContactMeasure
public import Kahler.Pluripotential.ContactRestriction
import Kahler.NormalizedProduct

/-! # A lower bound for the maximum of an envelope

The measure of the envelope has full mass and is carried by the
coincidence set. A density comparison of order n and multiplication
of the obstacle by r therefore cost exactly r^(n+1) in the energy.
-/
@[expose] public section
namespace Kahler.Contact
open MeasureTheory Set

variable {X : Type*} [MeasurableSpace X] {μ σ : Measure X}
  {u w : X → ℝ} {r s : ℝ} {n : ℕ}

/-- A contact estimate for two arbitrary measures. Only the envelope
measure needs mass one. No smoothness of the obstacle is used here. -/
theorem height_le [IsProbabilityMeasure σ] (hr : 0 ≤ r)
    (dom : σ ≤ ENNReal.ofReal (r^n) • μ)
    (support : σ = σ.restrict {x | w x = r * u x})
    (meas : MeasurableSet {x | w x = r * u x}) (upper : ∀ x, w x ≤ s)
    (neg : ∀ x, u x ≤ 0) (hi : Integrable u μ) :
    -s ≤ r^(1+n) * ∫ x, -u x ∂μ := by
  have dom₀ : σ ≤ ENNReal.ofReal (r^n) • μ.restrict univ := by rwa [Measure.restrict_univ]
  have bound := integral_le (pow_nonneg hr n) dom₀ (f := fun x => -u x)
    (fun x => neg_nonneg.mpr (neg x)) hi.neg
  have h : ∀ᵐ x ∂σ, -s ≤ r * -u x := by
    rw [support]
    filter_upwards [ae_restrict_mem meas] with x hx
    rw [mul_neg, ← show w x = r * u x from hx]
    exact neg_le_neg (upper x)
  have hσ : Integrable (fun x => -u x) σ :=
    (hi.neg.smul_measure ENNReal.ofReal_ne_top).mono_measure dom
  have lower := integral_mono_ae (integrable_const (-s)) (hσ.const_mul r) h
  rw [integral_const, probReal_univ, one_smul, integral_const_mul] at lower
  rw [pow_add, pow_one, mul_assoc]
  exact lower.trans (mul_le_mul_of_nonneg_left bound hr)

end Kahler.Contact

namespace Kahler.ComplexCover.Potential
open MeasureTheory Set

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [MetricSpace M]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {a : ComplexCover ι κ M} {b v : a.Potential} {u : M → ℝ}
  {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure]

/-- The support statement follows from the penalty limit alone.
The determinant bound on the contact set enters through dom. -/
theorem Represents.envelope_height (rep : b.Represents v u) (solve : b.AffineMA)
    (unit : (b.volume ν).real univ = 1) (neg : ∀ x, u x ≤ 0)
    {r s : ℝ} (hr : 0 ≤ r)
    (dom : a.mongeAmpere ν b.metric (b.envelope (fun x => r * u x)) ≤
      ENNReal.ofReal (r ^ Fintype.card ι) • v.volume ν)
    (top : IsGreatest (range fun x => b.envelope (fun y => r * u y) x - s) 0) :
    -s ≤ r^(1 + Fintype.card ι) * ∫ x, -u x ∂v.volume ν := by
  have cu := rep.continuousPSH.continuous
  have cf : Continuous (fun x => r * u x) := continuous_const.mul cu
  have env := solve.envelope_greatest cf
  let := solve.ma_probability unit env.1.1
  let := v.volume_finite ν
  exact Contact.height_le hr dom (solve.envelope_supported ν (fun _ _ _ => rfl) cf)
    (isClosed_eq env.1.1.continuous cf).measurableSet
    (fun x => sub_nonpos.mp (top.2 (mem_range_self x))) neg
    (cu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

end Kahler.ComplexCover.Potential
