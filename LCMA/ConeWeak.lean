module

public import LCMA.MixedProduct
public import LCMA.QuotientDirichlet

/-! # Sobolev derivatives of the periodic cone

Only the first elliptic factor contributes to the Dirichlet form.
The normalization constant is arbitrary in the one-variable identity.
-/
@[expose] public section
noncomputable section
namespace LCMA.MixedStrictness
open MeasureTheory Metric Set SmallQuotientBall
open scoped ContDiff

variable {Γ : AddSubgroup ℂ} [IsClosed (Γ : Set ℂ)]
    [MeasurableSpace (ℂ ⧸ Γ)] [BorelSpace (ℂ ⧸ Γ)] [CompactSpace (ℂ ⧸ Γ)]
    {μ : Measure (ℂ ⧸ Γ)} [μ.IsAddHaarMeasure]
local notation "q" => QuotientAddGroup.mk' Γ

private theorem slope (r : ℝ) (_ : r ∈ Ioc 0 1) : HasDerivAt profile (deriv profile r) r :=
  (profile_deriv r).differentiableAt.hasDerivAt

private theorem slope_zero : deriv profile 1 = 0 := by
  rw [(profile_deriv 1).deriv,sub_self,mul_zero]

theorem cone_weak (chart : Chart Γ 1) (c : ℝ) (v : ℂ) :
    let u := fun x : ℂ ⧸ Γ => cone x - c
    MemLp (directional u v) 2 μ ∧
    ∀ ξ : ℂ ⧸ Γ → ℝ, ContDiff ℝ 1 (ξ ∘ q) →
      (∫ x, u x * directional ξ v x ∂μ) = -∫ x, directional u v x * ξ x ∂μ := by
  have cd : Continuous (deriv profile) := by
    rw [show deriv profile = fun r => 2*(1-r) from funext fun _ => (profile_deriv _).deriv]
    fun_prop
  have m : MemLp (fun x : ℂ ⧸ Γ => deriv profile ‖x‖) 2 μ :=
    (cd.comp continuous_norm).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have cu : Continuous (fun x : ℂ ⧸ Γ => cone x - c) := by unfold cone profile; fun_prop
  have dim : 2 ≤ Module.finrank ℝ ℂ := Complex.finrank_real_complex.ge
  have : NullSingletonClass μ := null_singleton Γ volume μ chart one_pos
  have h := clipped_weak volume chart one_pos dim slope slope_zero
    (m.indicator measurableSet_ball.nullMeasurableSet) c
    (cu.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) v
  exact ⟨h.1,fun ξ sm => h.2 ξ
    ((QuotientAddGroup.isQuotientMap_mk Γ).continuous_iff.mpr sm.continuous) sm⟩

variable {Y : Type*} [MeasurableSpace Y] {τ : Measure Y}

/-- The full integral of the real gradient pairing for any orthonormal
frame on the first factor. The second variable is a parameter. -/
theorem pairing_eq (chart : Chart Γ 1) {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℝ ℂ) (c : ℝ)
    {ξ : (ℂ ⧸ Γ) × Y → ℝ} (sm : ∀ y, ContDiff ℝ 1 (fun z : ℂ => ξ (q z,y))) :
    pairing μ τ ξ = ∫ y, ∫ x, ∑ i,
      directional (fun z => cone z - c) (e i) x *
        directional (fun z => ξ (z,y)) (e i) x ∂μ ∂τ := by
  apply integral_congr_ae
  filter_upwards with y
  exact (directional_pairing volume (μ := μ) chart one_pos slope slope_zero e c
    (ξ := fun z => ξ (z,y)) (sm y)).symm

end LCMA.MixedStrictness
