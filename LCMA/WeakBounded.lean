module

public import LCMA.WeakSmoothing
import Kahler.Heat.HeatLinearity

/-! # Boundedness from one essential approximation error

Tian–Zheng (1.5a). The upper bound for the error holds on the whole
background L² space. For the reverse bound a zero mean removes the
constant mode. Both conclusions use extended norms, so unbounded data
need no choice of a pointwise representative.
-/

@[expose] public section
namespace LCMA
open Kahler Kahler.ComplexCover MeasureTheory
open scoped ENNReal

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover ι κ X} {b : a.Potential} {g : b.SameClass} {t : ℝ}
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
  {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  (p : SlicePoisson g E Y) (ht : 0 < t)

local notation "μ" => b.probability ν
local notation "H" => Lp ℝ 2 (μ)
local notation "R" => l2Resolvent w ν p ht

/-- Order and preservation of constants give contraction in essential sup norm. -/
theorem l2Resolvent_eLpNorm_top_le (u : H) :
    eLpNorm ⇑(R u) ∞ (μ) ≤ eLpNorm ⇑u ∞ (μ) := by
  rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable _),
    eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
  by_cases inf : eLpNormEssSup ⇑u (μ) = ∞
  · rw [inf]
    exact le_top
  let A := (eLpNormEssSup ⇑u (μ)).toReal
  have cap : ∀ᵐ x ∂(μ), |u x| ≤ A := by
    filter_upwards [show ∀ᵐ x ∂(μ), ‖u x‖ₑ ≤ eLpNormEssSup ⇑u (μ) from
      ae_le_eLpNormEssSup] with x hx
    rw [Real.eNorm_eq_ofReal_abs] at hx
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
      (hx.trans_eq (ENNReal.ofReal_toReal inf).symm)
  have bound := l2Resolvent_domination w ν p ht (F := u) (G := ContinuousMap.const X A) cap
  rw [continuousResolvent_const] at bound
  exact (eLpNormEssSup_le_of_ae_bound (C := A) bound).trans_eq (ENNReal.ofReal_toReal inf)

/-- No centering or smoothing is needed in this direction. -/
theorem essentialError_le_two_mul (u : H) :
    essentialError w ν p ht u ≤ 2 * eLpNorm ⇑u ∞ (μ) := by
  rw [essentialError, eLpNorm_congr_ae (Lp.coeFn_sub u (R u)), two_mul]
  exact (eLpNorm_sub_le le_top).trans (add_le_add le_rfl (l2Resolvent_eLpNorm_top_le w ν p ht u))

variable {α D : ℝ}

variable {ν} in
omit [CompactSpace X] in
/-- Test the Poisson estimate at zero source with the permissible bound one. -/
theorem PoissonHolder.nonneg (smooth : PoissonHolder ν g α D) : 0 ≤ D := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have bound := (smooth 0 0 (by simp) (by simp)
    (fun y => by simp [show g.val.laplacian 0 y = 0 from g.val.laplacian_const 0 y])
    1 zero_le_one (by simp)).1 x
  simpa using bound

/-- Recover the essential bound at any positive scale. The coefficient
of an infinite error is strictly positive, even if D vanishes. -/
theorem eLpNorm_top_le_essentialError_at (ha : 0 < α) (smooth : PoissonHolder ν g α D)
    {u : H} (zero : (∫ x, u x ∂(μ)) = 0) :
    eLpNorm ⇑u ∞ (μ) ≤ ENNReal.ofReal (1 + D * t⁻¹) * essentialError w ν p ht u := by
  have pos := add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg smooth.nonneg (inv_pos.mpr ht).le)
  by_cases inf : essentialError w ν p ht u = ∞
  · rw [inf, ENNReal.mul_top (ENNReal.ofReal_pos.mpr pos).ne']
    exact le_top
  let A := (essentialError w ν p ht u).toReal
  have finite : ENNReal.ofReal A = essentialError w ν p ht u := ENNReal.ofReal_toReal inf
  obtain ⟨v,eq,bound,_⟩ := l2Resolvent_smoothing w ν p ht ha smooth zero
    ENNReal.toReal_nonneg finite.ge
  have cap := (essentialError_le_iff w ν p ht ENNReal.toReal_nonneg).mp finite.ge
  rw [← eq] at cap
  have total : ∀ᵐ x ∂(μ), ‖u x‖ ≤ (1 + D * t⁻¹) * A := by
    filter_upwards [cap, ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (μ) v] with x hx hv
    rw [hv] at hx
    rw [Real.norm_eq_abs, add_mul, one_mul, mul_assoc]
    have tri := abs_sub_le (u x) (v x) 0
    simp only [sub_zero] at tri
    exact tri.trans (add_le_add hx (bound x))
  rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable _), ← finite, ← ENNReal.ofReal_mul pos.le]
  exact eLpNormEssSup_le_of_ae_bound total

/-- The unit scale of (1.5a). -/
theorem eLpNorm_top_le_essentialError (ha : 0 < α) (smooth : PoissonHolder ν g α D)
    {u : H} (zero : (∫ x, u x ∂(μ)) = 0) :
    eLpNorm ⇑u ∞ (μ) ≤ ENNReal.ofReal (1 + D) * essentialError w ν p zero_lt_one u := by
  simpa only [inv_one, mul_one] using
    eLpNorm_top_le_essentialError_at w ν p zero_lt_one ha smooth zero

theorem essentialError_lt_top_iff (ha : 0 < α) (smooth : PoissonHolder ν g α D)
    {u : H} (zero : (∫ x, u x ∂(μ)) = 0) :
    essentialError w ν p zero_lt_one u < ∞ ↔ eLpNorm ⇑u ∞ (μ) < ∞ := by
  constructor
  · intro h
    exact (eLpNorm_top_le_essentialError w ν p ha smooth zero).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h)
  · intro h
    exact (essentialError_le_two_mul w ν p zero_lt_one u).trans_lt
      (ENNReal.mul_lt_top (by simp) h)

end LCMA
