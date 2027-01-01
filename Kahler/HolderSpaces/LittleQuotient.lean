module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Topology.MetricSpace.Lipschitz

/-! # Pulling back a little Hölder quotient

The quotient is zero on the diagonal. Local uniform Lipschitz bounds
give continuity there even when the maps identify distinct points.
-/
@[expose] public section
noncomputable section
namespace Kahler.Little
open Filter
open scoped Topology NNReal

variable {X Z B A : Type*} [MetricSpace X] [MetricSpace Z]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [TopologicalSpace A] {β : ℝ}

def quotient (β : ℝ) (f : X → B) (z : X × X) : B :=
  (dist z.1 z.2 ^ β)⁻¹ • (f z.1 - f z.2)

@[simp] theorem quotient_diag (β : ℝ) (f : X → B) (x : X) :
    quotient β f (x,x) = 0 := by simp [quotient]

theorem norm_quotient (β : ℝ) (f : X → B) (z : X × X) :
    ‖quotient β f z‖ = ‖f z.1 - f z.2‖ / dist z.1 z.2 ^ β := by
  rw [quotient, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.rpow_nonneg dist_nonneg _)), div_eq_inv_mul]

theorem norm_quotient_comp_le (hb : 0 < β) (f : X → B) {K : ℝ≥0} {g : Z → X}
    (hl : LipschitzWith K g) (z : Z × Z) :
    ‖quotient β (f ∘ g) z‖ ≤ (K : ℝ) ^ β * ‖quotient β f (g z.1, g z.2)‖ := by
  by_cases same : g z.1 = g z.2
  · simp [quotient, same]
  have ne : z.1 ≠ z.2 := fun h => same (congrArg g h)
  have bound := Real.rpow_le_rpow dist_nonneg (hl.dist_le_mul z.1 z.2) hb.le
  rw [Real.mul_rpow K.coe_nonneg dist_nonneg] at bound
  simp only [norm_quotient, Function.comp_apply]
  rw [← mul_div_assoc, div_le_div_iff₀ (Real.rpow_pos_of_pos (dist_pos.mpr ne) _)
    (Real.rpow_pos_of_pos (dist_pos.mpr same) _), mul_comm ((K : ℝ)^β), mul_assoc]
  exact mul_le_mul_of_nonneg_left bound (norm_nonneg _)

theorem continuous_quotient_comp (hb : 0 < β) {f : A → X → B} {g : A → Z → X}
    (hf : Continuous (fun z : A × X => f z.1 z.2))
    (hq : Continuous (fun z : A × X × X => quotient β (f z.1) z.2))
    (hg : Continuous (fun z : A × Z => g z.1 z.2))
    (hl : ∀ a, ∃ K : ℝ≥0, ∀ᶠ b in 𝓝 a, LipschitzWith K (g b)) :
    Continuous (fun z : A × Z × Z => quotient β (f z.1 ∘ g z.1) z.2) := by
  have first : Continuous (fun z : A × Z × Z => g z.1 z.2.1) :=
    hg.comp (continuous_fst.prodMk continuous_snd.fst)
  have second : Continuous (fun z : A × Z × Z => g z.1 z.2.2) :=
    hg.comp (continuous_fst.prodMk continuous_snd.snd)
  refine continuous_iff_continuousAt.mpr ?_
  rintro ⟨a, x, y⟩
  by_cases same : x = y
  · subst y
    obtain ⟨K, hk⟩ := hl a
    have q : Continuous (fun z : A × Z × Z =>
        quotient β (f z.1) (g z.1 z.2.1, g z.1 z.2.2)) :=
      hq.comp (continuous_fst.prodMk (first.prodMk second))
    have small := ((q.tendsto (a,x,x)).norm.const_mul ((K : ℝ)^β))
    rw [quotient_diag, norm_zero, mul_zero] at small
    rw [ContinuousAt, quotient_diag, tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ small
    filter_upwards [continuousAt_fst.eventually hk] with z hz
    exact norm_quotient_comp_le hb (f z.1) hz z.2
  · have denom := (continuous_snd.fst.dist continuous_snd.snd :
        Continuous (fun z : A × Z × Z => dist z.2.1 z.2.2)).continuousAt
      (x := (a,x,y))
    exact ((denom.rpow_const (p := β) (.inr hb.le)).inv₀
        (Real.rpow_pos_of_pos (dist_pos.mpr same) β).ne').smul
      (((hf.comp (continuous_fst.prodMk first)).sub
        (hf.comp (continuous_fst.prodMk second))).continuousAt)

end Kahler.Little
