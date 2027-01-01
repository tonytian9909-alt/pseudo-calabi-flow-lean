module

public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Testing real Lᵖ pairings on measurable sets

Multiplication by an indicator acts on the original measure space. In
particular one can localize a functional before its density is known
to belong to the dual exponent.
-/
@[expose] public section
noncomputable section
namespace Kahler
open MeasureTheory Set ContinuousLinearMap
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

section Pair
variable [p.HolderConjugate q]

variable (μ p q) in
/-- Integral pairing of two real functions of conjugate exponents. -/
def realLpPairing : Lp ℝ p μ →L[ℝ] Lp ℝ q μ →L[ℝ] ℝ :=
  (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ p q

theorem realLpPairing_apply (g : Lp ℝ p μ) (f : Lp ℝ q μ) :
    realLpPairing μ p q g f = ∫ x, g x * f x ∂μ :=
  (ContinuousLinearMap.mul ℝ ℝ).lpPairing_eq_integral g f

theorem norm_realLpPairing_le (g : Lp ℝ p μ) :
    ‖realLpPairing μ p q g‖ ≤ ‖g‖ := by
  have b : ‖realLpPairing μ p q‖ ≤ 1 :=
    (ContinuousLinearMap.mul ℝ ℝ).norm_lpPairing_le.trans (opNorm_mul_le _ _)
  exact ((realLpPairing μ p q).le_opNorm g).trans (mul_le_of_le_one_left (norm_nonneg _) b)

theorem realLpPairing_indicator (g : Lp ℝ p μ) {s : Set X} (hs : MeasurableSet s)
    (hμ : μ s ≠ ∞) : realLpPairing μ p q g (indicatorConstLp q hs hμ (1:ℝ)) =
      ∫ x in s, g x ∂μ := by
  rw [realLpPairing_apply, ← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [indicatorConstLp_coeFn (p := q) (hs := hs) (hμs := hμ) (c := (1:ℝ))]
    with x hx
  by_cases h : x ∈ s <;> simp [hx, h]

end Pair

variable [IsFiniteMeasure μ]

/-- Unit indicators determine a continuous real functional for finite q. -/
theorem lp_eq_of_indicator (hq : q ≠ ∞) {L K : Lp ℝ q μ →L[ℝ] ℝ}
    (h : ∀ (s : Set X) (hs : MeasurableSet s),
      L (indicatorConstLp q hs (measure_ne_top μ s) (1:ℝ)) =
      K (indicatorConstLp q hs (measure_ne_top μ s) (1:ℝ))) : L = K := by
  apply ContinuousLinearMap.ext
  refine Lp.induction hq (fun f => L f = K f) ?_ ?_ (isClosed_eq L.continuous K.continuous)
  · intro c s hs hμ
    have e : indicatorConstLp q hs hμ.ne c =
        c • indicatorConstLp q hs hμ.ne (1:ℝ) := by
      apply Lp.ext
      grw [indicatorConstLp_coeFn, Lp.coeFn_smul, indicatorConstLp_coeFn]
      exact Filter.Eventually.of_forall fun x => by by_cases hx : x ∈ s <;> simp [hx]
    rw [Lp.simpleFunc.coe_indicatorConst, e, map_smul, map_smul, h]
  · intro f g hf hg _ a b
    rw [map_add, map_add, a, b]

variable (μ q) in
/-- Cut a test function down to a measurable set, preserving its ambient Lᵠ space. -/
def lpCut {s : Set X} (hs : MeasurableSet s) : Lp ℝ q μ →L[ℝ] Lp ℝ q μ :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL μ ∞ q q
    (indicatorConstLp ∞ hs (measure_ne_top μ s) (1:ℝ))

theorem norm_lpCut_le {s : Set X} (hs : MeasurableSet s) : ‖lpCut μ q hs‖ ≤ 1 := by
  have a : ‖(ContinuousLinearMap.mul ℝ ℝ).holderL μ ∞ q q‖ ≤ 1 :=
    (ContinuousLinearMap.mul ℝ ℝ).norm_holderL_le.trans (opNorm_mul_le _ _)
  have b : ‖indicatorConstLp ∞ hs (measure_ne_top μ s) (1:ℝ)‖ ≤ 1 :=
    norm_indicatorConstLp_le.trans (by simp)
  exact (le_opNorm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) a).trans b)

theorem lpCut_indicator {s t : Set X} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    lpCut μ q hs (indicatorConstLp q ht (measure_ne_top μ t) (1:ℝ)) =
      indicatorConstLp q (ht.inter hs) (measure_ne_top μ _) (1:ℝ) := by
  apply Lp.ext
  rw [lpCut, holderL_apply_apply]
  grw [coeFn_holder, indicatorConstLp_coeFn]
  filter_upwards [indicatorConstLp_coeFn (p := ∞) (hs := hs) (hμs := measure_ne_top μ s)
    (c := (1:ℝ)), indicatorConstLp_coeFn (p := q) (hs := ht) (hμs := measure_ne_top μ t)
    (c := (1:ℝ))] with x a b
  by_cases hx : x ∈ s <;> by_cases hy : x ∈ t <;> simp [a, b, hx, hy]

end Kahler
