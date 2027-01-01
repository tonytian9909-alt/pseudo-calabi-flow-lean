module

public import LCMA.SourceError

/-! # Common exponents for the trace and modulus estimates -/
@[expose] public section
noncomputable section
namespace LCMA
open Kahler Kahler.ComplexCover MeasureTheory

/-- D controls Poisson smoothing, C the continuous approximation
and T the trace barrier. The density bound is kept separate. -/
structure ModulusConstants where
  α : ℝ
  η : ℝ
  D : ℝ
  C : ℝ
  T : ℝ
  pos : 0 < α
  lt : α < 1
  eta_pos : 0 < η
  eta_lt : η < 1
  smoothing_nn : 0 ≤ D
  approximation_pos : 0 < C
  trace_nn : 0 ≤ T

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover ι κ X} {b : a.Potential} {g : b.SameClass}
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
  {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  (p : SlicePoisson g E Y)

/-- The estimates hold at every scale with the same constants. -/
structure SliceBounds (p : SlicePoisson g E Y) (s : ModulusConstants) : Prop where
  smooth : PoissonHolder ν g s.α s.D
  upper : ModulusApproximation w ν p s.η s.C
  barrier : ∀ t : ℝ, ∀ ht : 0 < t, t ≤ 1 →
    let Z : C(X, ℝ) := ⟨_, a.continuous_test (twice_trace_source b g.val)⟩
    ∀ x, t * continuousResolvent w ν p ht Z x ≤ s.T * t ^ s.η

variable {w ν p} in
theorem ModulusApproximation.weaken {η θ C : ℝ}
    (h : ModulusApproximation w ν p η C) (hc : 0 ≤ C) (le : θ ≤ η) :
    ModulusApproximation w ν p θ C := by
  intro t ht ht₁ v x
  exact (h t ht ht₁ v x).trans (mul_le_mul_of_nonneg_left
    (continuousModulus_monotone v (Real.rpow_le_rpow_of_exponent_ge ht ht₁
      (div_le_div_of_nonneg_right le zero_le_two))) hc)

variable {I : Type*} {d : Family I X} {f : I → b.SameClass}

/-- On (0,1] one can lower either exponent without changing the
coefficient. Fix the common constants before choosing a metric. -/
theorem CoverEstimates.uniformBounds (est : CoverEstimates d f)
    (poisson : ∀ i, SlicePoisson (f i) E Y)
    (hp : UniformMovingPoincare (b.energyFamily w ν))
    (base : b.BackgroundDistance)
    (density : ∀ i, b.ratio (f i).val = d.F i)
    (trace : ∀ i x, Wedge.trace (b.frame (f i).val x).w = d.trace i x)
    (B : ℝ) (hB : 0 ≤ B) :
    ∃ s : ModulusConstants, ∀ i, (∀ x, |d.F i x| ≤ B) →
      SliceBounds w ν (poisson i) s := by
  obtain ⟨α,D,ha,la,hd,smooth⟩ := est.decay.poissonHolder w ν hp density B hB
  obtain ⟨η,C,he,le,hc,upper⟩ := est.trace.modulus w ν poisson base density trace B hB
  obtain ⟨θ,T,hθ,_,hT,cap⟩ := est.trace B hB
  refine ⟨⟨α,min η θ,D,C,T,ha,la,lt_min he hθ,(min_le_left _ _).trans_lt le,hd,hc,hT⟩,?_⟩
  intro i hi
  refine ⟨smooth i hi, (upper i hi).weaken hc.le (min_le_left _ _), ?_⟩
  intro t ht ht₁ Z x
  obtain ⟨z,hz,eq⟩ := (trace_exists_unique w ν (poisson i) ht).exists
  have ev := continuousResolvent_trace w ν (poisson i) ht hz eq x
  simp_rw [density, trace] at eq
  exact ev.trans_le (((cap i hi t ht ht₁ z hz eq x).2).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge ht ht₁
      (min_le_right η θ)) hT))

/-- The logarithmic cap uses only the two numbers in (1.3). -/
def logCap (l L : ℝ) : ℝ := max |Real.log l| |Real.log L|

theorem logCap_nonneg (l L : ℝ) : 0 ≤ logCap l L := le_max_of_le_left (abs_nonneg _)

theorem abs_le_logCap {l L r : ℝ} (hl : 0 < l)
    (lo : l ≤ Real.exp r) (hi : Real.exp r ≤ L) : |r| ≤ logCap l L := by
  have hlo := Real.log_le_log hl lo
  have hhi := Real.log_le_log (Real.exp_pos r) hi
  rw [Real.log_exp] at hlo hhi
  exact abs_le.mpr ⟨neg_le.mp ((neg_le_neg hlo).trans
    ((neg_le_abs _).trans (le_max_left _ _))),
    hhi.trans ((le_abs_self _).trans (le_max_right _ _))⟩

end LCMA
