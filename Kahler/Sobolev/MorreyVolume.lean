module

public import Kahler.Sobolev.MorreyJet
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.NormNum

/-! # Restriction and volume units in classical Sobolev bounds

All four terms in the third-order bound are unrooted moments. The same
Haar factor therefore applies to every exponent, derivative and domain.
Restriction uses integrability on the larger compact set.
-/

@[expose] public section
namespace Kahler.Morrey
open MeasureTheory Set
open scoped NNReal

variable {W B : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [MeasurableSpace W] [NormedAddCommGroup B] [NormedSpace ℝ B]
  {ν : Measure W} {K D U : Set W} {q A : ℝ} {f : W → B}

theorem FirstBound.smul (h : FirstBound ν D q A f) (c : ℝ≥0) :
    FirstBound (c • ν) D q (c * A) f := by
  rw [FirstBound, Measure.restrict_smul, integral_smul_nnreal_measure,
    integral_smul_nnreal_measure, NNReal.smul_def, NNReal.smul_def, smul_eq_mul, smul_eq_mul]
  exact ⟨mul_le_mul_of_nonneg_left h.1 c.coe_nonneg, mul_le_mul_of_nonneg_left h.2 c.coe_nonneg⟩

theorem ThirdBound.smul (h : ThirdBound ν D q A f) (c : ℝ≥0) :
    ThirdBound (c • ν) D q (c * A) f :=
  ⟨h.1.smul c, h.2.smul c⟩

variable [BorelSpace W]

/-- A change of coordinate volume fixes the new bound before choosing
any chart domain, exponent or field. -/
theorem ThirdBound.changeHaar [FiniteDimensional ℝ W] (ν μ : Measure W)
    [ν.IsAddHaarMeasure] [μ.IsAddHaarMeasure]
    (A : ℝ) (hA : 0 ≤ A) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ (D : Set W) (q : ℝ) (f : W → B),
      ThirdBound ν D q A f → ThirdBound μ D q S f := by
  let c := Measure.addHaarScalarFactor μ ν
  refine ⟨c * A, mul_nonneg c.coe_nonneg hA, fun D q f h => ?_⟩
  rw [Measure.isAddLeftInvariant_eq_smul μ ν]
  exact h.smul c

variable [IsFiniteMeasureOnCompacts ν]

omit [NormedSpace ℝ W] [NormedSpace ℝ B] in
private theorem restrict_moment (hk : IsCompact K) (hf : ContinuousOn f K)
    (hq : 0 < q) (hd : D ⊆ K) (h : (∫ z in K, ‖f z‖ ^ q ∂ν) ≤ A) :
    (∫ z in D, ‖f z‖ ^ q ∂ν) ≤ A := by
  have cp := hf.norm.rpow_const (p := q) fun _ _ => .inr hq.le
  exact (setIntegral_mono_set (cp.integrableOn_compact hk)
    (ae_of_all (ν.restrict K) fun z => Real.rpow_nonneg (norm_nonneg (f z)) _)
    (Filter.Eventually.of_forall hd)).trans h

theorem FirstBound.mono (h : FirstBound ν K q A f) (hk : IsCompact K) (ho : IsOpen U)
    (sub : K ⊆ U) (hf : ContDiffOn ℝ 1 f U) (hq : 0 < q) (hd : D ⊆ K) :
    FirstBound ν D q A f :=
  ⟨restrict_moment hk (hf.continuousOn.mono sub) hq hd h.1,
    restrict_moment hk ((hf.fderiv_of_isOpen ho (m := 0) (by norm_num)).continuousOn.mono sub)
      hq hd h.2⟩

/-- No regularity of the smaller domain's boundary is required. -/
theorem ThirdBound.mono (h : ThirdBound ν K q A f) (hk : IsCompact K) (ho : IsOpen U)
    (sub : K ⊆ U) (hf : ContDiffOn ℝ 3 f U) (hq : 0 < q) (hd : D ⊆ K) :
    ThirdBound ν D q A f := by
  have d : ContDiffOn ℝ 2 (fderiv ℝ f) U := hf.fderiv_of_isOpen ho (by norm_num)
  exact ⟨h.1.mono hk ho sub (hf.of_le (by norm_num)) hq hd,
    h.2.mono hk ho sub (d.fderiv_of_isOpen ho (by norm_num)) hq hd⟩

end Kahler.Morrey
