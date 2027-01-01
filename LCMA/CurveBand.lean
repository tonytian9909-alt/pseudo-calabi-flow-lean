module

public import LCMA.CurveShift
public import LCMA.LogSplit
public import LCMA.LogBandEstimate

/-! # Tian–Zheng Claim 5.22 and (5.45b) on curves

Use the same actual weak shift for both estimates. The first works
with the exact mass before any logarithmic integrability is imposed.
-/
@[expose] public section
namespace LCMA
open Kahler Kahler.ComplexCover MeasureTheory LogBands LogBandEstimate
open scoped ENNReal

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover ι κ X} {b : a.Potential} {g : b.SameClass}
  {w : a.Partition} {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure]
  {s : ModulusConstants} {C B t m K : ℝ} {f : X → ℝ}

local notation "μ" => b.probability ν

/-- The source belongs to L² for each fixed band. No L² condition
is imposed on f. -/
theorem band_data (hf : AEMeasurable f μ) (B : ℝ) :
    let h := (band_memLp hf B 2).toLp _
    0 ≤ h ∧ (∀ᵐ x ∂μ, |h x| ≤ Real.exp (2*B)) ∧
      (∫ x, |h x| ∂μ) = lpNorm (band f B) 1 μ := by
  intro h
  have ae := (band_memLp hf B 2).coeFn_toLp
  refine ⟨(Lp.coeFn_nonneg _).mp ?_,?_,?_⟩
  · filter_upwards [ae] with x hx
    exact (band_nonneg f B x).trans_eq hx.symm
  · filter_upwards [ae] with x hx
    exact (congrArg abs hx).trans_le
      ((abs_of_nonneg (band_nonneg f B x)).trans_le (band_le_exp f B x))
  · have eq : (∫ x, band f B x ∂μ) = lpNorm (band f B) 1 μ := by
      simpa only [Nat.cast_one,pow_one] using (lpNorm_pow_eq hf Nat.one_pos B).symm
    refine (integral_congr_ae ?_).trans eq
    filter_upwards [ae] with x hx
    exact (congrArg abs hx).trans (abs_of_nonneg (band_nonneg f B x))

namespace CurveShift
variable (est : CurveShift ν b C) (e : WeakEstimates w ν g s)
  (hf : AEMeasurable f (b.probability ν)) (ht : 0 < t) (le : t ≤ 1) (hb : 1 ≤ B)
include est le hb

theorem band_split :
    ∃ Z : ℝ, 0 ≤ Z ∧ eLpNorm (⇑(e.bandSolution hf ht B)) ∞ μ = ENNReal.ofReal Z ∧
      (1 - Real.exp (-1)) * Z ≤ cutoff 1 B * Real.exp (2*B) +
        C * lpNorm (band f B) 1 μ * Real.log (1 / cutoff 1 B) := by
  obtain ⟨nn,size,eq⟩ := band_data hf B
  have sol := (e.unique t ht ((band_memLp hf B 2).toLp _)).choose_spec.1
  rw [← eq]
  exact est g sol ht le (cutoff_pos one_pos B) (cutoff_lt one_pos hb).le nn
    (Real.exp_pos _).le size

theorem band_mass :
    eLpNorm (⇑(e.bandSolution hf ht B)) ∞ μ ≤
      ENNReal.ofReal (curveConstant C * (Real.exp (-B) + B * lpNorm (band f B) 1 μ)) := by
  obtain ⟨Z,_,eq,split⟩ := est.band_split e hf ht le hb
  exact eq.trans_le (ENNReal.ofReal_le_ofReal
    (curve_moment hb lpNorm_nonneg le_rfl split le_rfl))

theorem band_log (hm : 0 ≤ m)
    (int : Integrable (fun x => |f x| * height f x ^ m) μ)
    (cap : (∫ x, |f x| * height f x ^ m ∂μ) ≤ K) :
    eLpNorm (⇑(e.bandSolution hf ht B)) ∞ μ ≤
      ENNReal.ofReal (curveConstant C * (Real.exp (-B) + K * B ^ (-(m-1)))) := by
  have norm : lpNorm (band f B) 1 μ ≤ K * B ^ (-m) := by
    simpa only [Nat.cast_one,inv_one,Real.rpow_one,div_one] using
      LogBands.lpNorm_le hf Nat.one_pos hm (one_pos.trans_le hb)
        (by simpa only [pow_one] using int) (K := K) (by simpa only [pow_one] using cap)
  obtain ⟨Z,_,eq,split⟩ := est.band_split e hf ht le hb
  exact eq.trans_le (ENNReal.ofReal_le_ofReal
    (curve hb lpNorm_nonneg le_rfl norm split le_rfl))

end CurveShift
end LCMA
