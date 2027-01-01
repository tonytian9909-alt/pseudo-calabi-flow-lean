module

public import Kahler.Sobolev.MorreyInterior

/-! # Homogeneous interior Morrey estimates

The constant comes from the unit moment ball. Approximating the norm
bound from above also covers vanishing moments.
-/
@[expose] public section
namespace Kahler.Morrey
open Filter MeasureTheory Set
open scoped Topology

variable {W B : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [MeasurableSpace W]
  [NormedAddCommGroup B] [NormedSpace ℝ B] {K D U : Set W} {q α : ℝ}

theorem FirstBound.scale {ν : Measure W} {f : W → B} {A : ℝ}
    (h : FirstBound ν D q A f) (c : ℝ) : FirstBound ν D q (‖c‖ ^ q * A) (c • f) := by
  simp only [FirstBound, fderiv_const_smul_field, Pi.smul_apply, norm_smul,
    Real.mul_rpow (norm_nonneg _) (norm_nonneg _), integral_const_mul]
  have hc := Real.rpow_nonneg (norm_nonneg c) q
  exact ⟨mul_le_mul_of_nonneg_left h.1 hc, mul_le_mul_of_nonneg_left h.2 hc⟩

variable [FiniteDimensional ℝ W] [BorelSpace W] [CompleteSpace B] (ν : Measure W)
  [ν.IsAddHaarMeasure]

theorem interior_linear_bound [CompactSpace ↥K] (hk : IsCompact K) (hd : IsCompact D)
    (ho : IsOpen U) (sub : D ⊆ U) (near : K ⊆ interior D)
    (hq : 1 ≤ q) (ha : 0 < α) (gap : α ≤ exponent W q) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ f : W → B, ContDiffOn ℝ 1 f U →
      ∀ A : ℝ, 0 ≤ A → FirstBound ν D q (A ^ q) f →
      ∀ u : Little.Space α ↥K B, (∀ x : K, Little.ev x u = f x) → ‖u‖ ≤ L * A := by
  obtain ⟨L,hL,unit⟩ := interior_bound (B := B) ν hk hd ho sub near hq ha gap zero_le_one
  refine ⟨L,hL,fun f hf A hA cap u e => ?_⟩
  have lim : Tendsto (fun r : ℝ => L * r) (𝓝[>] A) (𝓝 (L * A)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).const_mul L
  refine ge_of_tendsto lim ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have pos : 0 < r := hA.trans_lt hr
  have cost : ‖r⁻¹‖ ^ q * A ^ q ≤ 1 := by
    rw [Real.norm_of_nonneg (inv_nonneg.mpr pos.le), Real.inv_rpow pos.le,
      inv_mul_le_iff₀ (Real.rpow_pos_of_pos pos _), mul_one]
    exact Real.rpow_le_rpow hA (le_of_lt hr) (zero_le_one.trans hq)
  have h := cap.scale r⁻¹
  have bound := unit (r⁻¹ • f) (hf.const_smul r⁻¹) ⟨h.1.trans cost, h.2.trans cost⟩
    (r⁻¹ • u) (fun x => by rw [map_smul, e, Pi.smul_apply])
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr pos.le), inv_mul_le_iff₀ pos,
    mul_comm r] at bound
  exact bound

end Kahler.Morrey
