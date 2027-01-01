module

public import Kahler.HolomorphicMinimum
public import Kahler.Mollify
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity

/-! # Holomorphic representatives from mollification

An L¹ bound on the original function bounds every local L¹ mass of
its mollifications. If all sufficiently small mollifications are
holomorphic on a fixed open set, compactness and differentiation of
integrals identify a holomorphic representative on that set.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Filter Set Topology ContinuousLinearMap
open scoped Convolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure]

/-- Convolution with a nonnegative bump of mass one contracts the L¹ norm. -/
theorem Mollify.integral_norm_smooth_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (b : ContDiffBump (0 : E)) {f : E → F} (hf : Integrable f ν) :
    Integrable (smooth ν b f) ν ∧
      (∫ x, ‖smooth ν b f x‖ ∂ν) ≤ ∫ x, ‖f x‖ ∂ν := by
  have hi : Integrable (smooth ν b f) ν := b.integrable_normed.integrable_convolution _ hf
  have bound (x : E) : ‖smooth ν b f x‖ ≤ smooth ν b (fun y => ‖f y‖) x := by
    simp only [smooth, convolution_def, lsmul_apply]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    simp only [norm_smul, Real.norm_of_nonneg (b.nonneg_normed _), smul_eq_mul]
  have m : Integrable (smooth ν b (fun y => ‖f y‖)) ν :=
    b.integrable_normed.integrable_convolution _ hf.norm
  refine ⟨hi, (integral_mono hi.norm m bound).trans_eq ?_⟩
  rw [smooth, integral_convolution _ b.integrable_normed hf.norm, b.integral_normed,
    lsmul_apply, one_smul]

variable [NormedSpace ℂ E] [FiniteDimensional ℂ E] [Nontrivial E]

/-- Only the mollifications have to be holomorphic, and only on U. -/
theorem holomorphic_of_mollifications {f : E → ℂ} {U : Set E} {δ : ℝ}
    (hf : Integrable f ν) (op : IsOpen U) (hd : 0 < δ)
    (reg : ∀ b : ContDiffBump (0 : E), b.rOut ≤ δ →
      ∀ x ∈ U, ContDiffAt ℂ 2 (Mollify.smooth ν b f) x) :
    ∃ g, (∀ x ∈ U, ContDiffAt ℂ 2 g x) ∧ g =ᵐ[ν.restrict U] f := by
  let r (n : ℕ) := δ / ↑(n+1)
  have hr (n) : 0 < r n := by unfold r; positivity
  let b (n : ℕ) : ContDiffBump (0 : E) := ⟨_, _, half_pos (hr n), half_lt_self (hr n)⟩
  have small (n) : (b n).rOut ≤ δ :=
    div_le_self hd.le (Nat.one_le_cast.mpr (Nat.succ_pos n))
  have lim : Tendsto (fun n => (b n).rOut) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat δ).comp (tendsto_add_atTop_nat 1)
  have ratio : ∀ᶠ n in atTop, (b n).rOut ≤ 2 * (b n).rIn :=
    Eventually.of_forall fun n => (mul_div_cancel₀ (r n) two_ne_zero).symm.le
  have ae := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (φ := b) lim ratio hf.locallyIntegrable
  have hol := fun n => reg (b n) (small n)
  obtain ⟨g,φ,mono,conv⟩ := holomorphic_subseq_of_mass ν op zero_lt_one hol (by
    intro x hx
    refine ⟨U,op.mem_nhds hx,Subset.rfl,op.measurableSet,fun _ => 1,1,∫ y, ‖f y‖ ∂ν,
      zero_lt_one,fun _ _ => le_rfl,fun n => ?_⟩
    simp only [Real.rpow_one, mul_one]
    obtain ⟨int,cap⟩ := Mollify.integral_norm_smooth_le (b n) hf
    exact ⟨int.norm.integrableOn, (setIntegral_le_integral int.norm
      (ae_of_all _ fun _ => norm_nonneg _)).trans cap⟩)
  refine ⟨g,holomorphic_limit op (fun n => hol (φ n)) conv,?_⟩
  filter_upwards [ae_restrict_mem op.measurableSet,ae_restrict_of_ae ae] with y hy h
  exact tendsto_nhds_unique (conv.tendsto_at hy) (h.comp mono.tendsto_atTop)

end Kahler
