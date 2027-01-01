module

public import LCMA.MixedTorus
public import Kahler.PowerDomination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Strictness of mixed domination on a product

The cone is pulled back from the first elliptic factor. Differentiation
therefore has only a first component. The Dirichlet pairing is evaluated
by slicing a general test, without a tensor product assumption on it.
-/
@[expose] public section
noncomputable section
namespace LCMA.MixedStrictness
open Kahler MeasureTheory Metric Set SmallQuotientBall
open scoped ENNReal ContDiff

variable {Γ : AddSubgroup ℂ} [IsClosed (Γ : Set ℂ)]
    [MeasurableSpace (ℂ ⧸ Γ)] [BorelSpace (ℂ ⧸ Γ)] [CompactSpace (ℂ ⧸ Γ)]
    {μ : Measure (ℂ ⧸ Γ)} [μ.IsAddHaarMeasure]
    {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
    {τ : Measure Y} [IsFiniteMeasure τ]
local notation "q" => QuotientAddGroup.mk' Γ
local notation "T" => (ℂ ⧸ Γ) × Y
local notation "ρ" => μ.prod τ

def productCone (z : T) := cone z.1

omit [IsClosed (Γ : Set ℂ)] [MeasurableSpace (ℂ ⧸ Γ)] [BorelSpace (ℂ ⧸ Γ)]
    [CompactSpace (ℂ ⧸ Γ)] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] in
theorem product_lipschitz (x y : T) :
    |productCone x - productCone y| ≤ 2 * dist x y := by
  rw [Prod.dist_eq]
  exact (cone_lipschitz x.1 y.1).trans
    (mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le_two)

def pairing (μ : Measure (ℂ ⧸ Γ)) (τ : Measure Y) (ξ : T → ℝ) :=
  ∫ y, dirichlet Γ volume μ 1 (deriv profile) (fun x => ξ (x,y)) ∂τ

theorem product_equation (chart : Chart Γ 1) {ξ : T → ℝ} (ct : Continuous ξ)
    (sm : ∀ y, ContDiff ℝ 1 (fun z : ℂ => ξ (q z,y))) :
    (∫ z, ξ z * productForcing z ∂(ρ)) = -(pairing μ τ ξ) / 2 := by
  obtain ⟨M,hM⟩ := (HasCompactSupport.of_compactSpace _).exists_bound_of_continuous ct
  have int := (product_integrable (μ := μ) (τ := τ) chart).bdd_mul
    ct.aestronglyMeasurable (ae_of_all _ hM)
  rw [integral_prod_symm _ int]
  have eq : pairing μ τ ξ = -2 * ∫ y, ∫ x, ξ (x,y) * productForcing (x,y) ∂μ ∂τ := by
    unfold pairing
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    have aux := green_cone (μ := μ) chart (ξ := fun x => ξ (x,y))
      (ct.comp (continuous_id.prodMk continuous_const)) (sm y)
    simp only [productForcing, mul_comm (ξ _)]
    linarith only [aux]
  rw [eq]
  ring

omit [MetricSpace Y] [BorelSpace Y] [CompactSpace Y] in
/-- A finite dominating measure of any kind is impossible. In
particular a normalized Monge–Ampère measure cannot work. -/
theorem no_power_decomposition (chart : Chart Γ 1) (ht : τ ≠ 0)
    {n : ℕ} (hn : 2 ≤ n) (A K B : ℝ) {r : T → ℝ} (hr : AEMeasurable r (ρ))
    {m : Measure T} [IsFiniteMeasure m]
    (cap : weightMeasure (ρ) (fun x => |r x| ^ n) ≤ ENNReal.ofReal (B^n) • m) :
    ¬ ∀ᵐ x ∂(ρ), |productForcing x| ≤ A + K * n + |r x| :=
  product_no_power_bound chart ht hn _ (memLp_of_power_domination
    (lt_of_lt_of_le (by decide : 0 < 2) hn) hr ENNReal.ofReal_ne_top cap)

/-- The mixed measure acts on *all* smooth tests by the density n+f.
Only C¹ regularity along the first factor is needed in this identity. -/
theorem product_mixed (chart : Chart Γ 1) {n : ℕ} (hn : 2 ≤ n)
    {ξ : T → ℝ} (ct : Continuous ξ)
    (sm : ∀ y, ContDiff ℝ 1 (fun z : ℂ => ξ (q z,y))) :
    (∫ z, ξ z * |(n : ℝ) + productForcing z| ∂(ρ)) =
      (∫ z, ξ z * n ∂(ρ)) - pairing μ τ ξ / 2 := by
  obtain ⟨M,hM⟩ := (HasCompactSupport.of_compactSpace _).exists_bound_of_continuous ct
  have int := (product_integrable (μ := μ) (τ := τ) chart).bdd_mul
    ct.aestronglyMeasurable (ae_of_all _ hM)
  have int₀ := (ct.integrable_of_hasCompactSupport
    (μ := ρ) (HasCompactSupport.of_compactSpace _)).mul_const (n : ℝ)
  rw [sub_eq_add_neg, ← neg_div, ← product_equation chart ct sm, ← integral_add int₀ int]
  apply integral_congr_ae
  filter_upwards with z
  unfold productForcing
  rw [abs_of_nonneg (forcing_mixed hn z.1).1, mul_add]

omit [IsClosed (Γ : Set ℂ)] [MeasurableSpace (ℂ ⧸ Γ)] [BorelSpace (ℂ ⧸ Γ)]
    [CompactSpace (ℂ ⧸ Γ)] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [MetricSpace Y] in
theorem product_decomposition {n : ℕ} (hn : 2 ≤ n) (z : T) :
    |productForcing z| ≤ n + |(n : ℝ) + productForcing z| :=
  (forcing_mixed hn z.1).2.trans (add_le_add_right (le_abs_self _) _)

variable (μ τ)

def normalizedCone (z : T) := productCone z - ∫ w, productCone w ∂(ρ)

omit [IsClosed (Γ : Set ℂ)] [BorelSpace (ℂ ⧸ Γ)] [CompactSpace (ℂ ⧸ Γ)]
    [BorelSpace Y] [CompactSpace Y] [μ.IsAddHaarMeasure] [IsFiniteMeasure τ] in
theorem normalized_lipschitz (x y : T) :
    |normalizedCone μ τ x - normalizedCone μ τ y| ≤ 2 * dist x y := by
  unfold normalizedCone
  rw [sub_sub_sub_cancel_right]
  exact product_lipschitz x y

theorem normalized_centered [IsProbabilityMeasure μ] [IsProbabilityMeasure τ] :
    (∫ z, normalizedCone μ τ z ∂(ρ)) = 0 := by
  have ct : LipschitzWith 2 (productCone (Γ := Γ) (Y := Y)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq]
    simpa using product_lipschitz x y
  unfold normalizedCone
  rw [integral_sub (ct.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) (integrable_const _), integral_const]
  simp

end LCMA.MixedStrictness
