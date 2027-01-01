module

public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # The affine rescaling in the Morrey estimate

The domain of integration can be any compact set. Translation preserves
the chosen Haar normalization, and dilation contributes the real dimension.
-/
@[expose] public section
namespace Kahler.Morrey
open Set Metric MeasureTheory
open scoped Pointwise

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W] (ν : Measure W) [ν.IsAddHaarMeasure]
  {D : Set W} {q A t : ℝ} {x v : W} {g : W → ℝ}

theorem setIntegral_affine (s : Set W) (f : W → ℝ) (x v : W) (ht : 0 < t) :
    (∫ z in s, f (x + t • (v + z)) ∂ν) =
      (t ^ Module.finrank ℝ W)⁻¹ *
        ∫ y in (fun z => x + t • (v + z)) '' s, f y ∂ν := by
  simp_rw [smul_add, ← add_assoc]
  let y := x + t • v
  rw [ν.setIntegral_comp_smul_of_pos (fun z => f (y + z)) s ht, smul_eq_mul,
    ← (measurePreserving_add_left ν y).setIntegral_image_emb
      (MeasurableEquiv.addLeft y).measurableEmbedding f (t • s),
    ← image_smul, image_image]

private theorem scaled_le (m : ℕ) (ht : 0 < t) (hq : 1 ≤ q) {u : ℝ} (hu : 0 ≤ u) :
    t ^ ((m : ℝ) / q) * u ≤ 1 + t ^ m * u ^ q := by
  have p := Real.rpow_pos_of_pos ht ((m : ℝ) / q)
  rcases le_total (t ^ ((m : ℝ) / q) * u) 1 with h | h
  · exact h.trans (le_add_of_nonneg_right
      (mul_nonneg (pow_nonneg ht.le _) (Real.rpow_nonneg hu _)))
  · have e := Real.self_le_rpow_of_one_le h hq
    rw [Real.mul_rpow p.le hu, ← Real.rpow_mul ht.le,
      div_mul_cancel₀ _ (zero_lt_one.trans_le hq).ne', Real.rpow_natCast] at e
    exact e.trans (le_add_of_nonneg_left zero_le_one)

theorem integral_scale_on {s : Set W} (hs : IsCompact s) (hd : IsCompact D)
    (hg : ContinuousOn g D) (hn : ∀ z ∈ D, 0 ≤ g z) (hq : 1 ≤ q)
    (cap : (∫ z in D, g z ^ q ∂ν) ≤ A) (ht : 0 < t)
    (maps : MapsTo (fun z => x + t • (v + z)) s D) :
    (∫ z in s, g (x + t • (v + z)) ∂ν) ≤
      (ν.real s + A) * t ^ (-(Module.finrank ℝ W : ℝ) / q) := by
  let F := fun z => x + t • (v + z)
  let m := Module.finrank ℝ W
  have c : Continuous F :=
    continuous_const.add (continuous_const.smul (continuous_const.add continuous_id))
  have cp := hg.rpow_const (p := q) fun _ _ => .inr (zero_le_one.trans hq)
  have ig : Integrable (fun z => g (F z)) (ν.restrict s) :=
    (hg.comp c.continuousOn maps).integrableOn_compact hs
  have ip : Integrable (fun z => g (F z) ^ q) (ν.restrict s) :=
    (cp.comp c.continuousOn maps).integrableOn_compact hs
  have i1 : Integrable (fun _ => (1:ℝ)) (ν.restrict s) :=
    continuousOn_const.integrableOn_compact hs
  have scaled := setIntegral_mono_on
    (ig.const_mul (t ^ ((m : ℝ) / q))) (i1.add (ip.const_mul (t ^ m))) hs.measurableSet
    (fun z hz => scaled_le m ht hq (hn _ (maps hz)))
  simp only [Pi.add_apply] at scaled
  rw [integral_const_mul, integral_add i1 (ip.const_mul (t ^ m)), setIntegral_const,
    smul_eq_mul, mul_one, integral_const_mul] at scaled
  have sub : (∫ z in F '' s, g z ^ q ∂ν) ≤ A := by
    refine (setIntegral_mono_set (cp.integrableOn_compact hd) ?_
      (Filter.Eventually.of_forall maps.image_subset)).trans cap
    filter_upwards [ae_restrict_mem hd.measurableSet] with z hz
    exact Real.rpow_nonneg (hn z hz) _
  have eq : (∫ z in s, g (F z) ^ q ∂ν) = (t ^ m)⁻¹ * (∫ z in F '' s, g z ^ q ∂ν) :=
    setIntegral_affine ν s (fun z => g z ^ q) x v ht
  rw [eq, mul_inv_cancel_left₀ (pow_ne_zero m ht.ne')] at scaled
  rw [neg_div, Real.rpow_neg ht.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos ht _),
    mul_comm]
  exact scaled.trans (add_le_add le_rfl sub)

theorem integral_scale (hd : IsCompact D) (hg : ContinuousOn g D)
    (hn : ∀ z ∈ D, 0 ≤ g z) (hq : 1 ≤ q) (cap : (∫ z in D, g z ^ q ∂ν) ≤ A)
    (ht : 0 < t) (maps : MapsTo (fun z => x + t • (v + z)) (closedBall (0:W) 1) D) :
    (∫ z in closedBall (0:W) 1, g (x + t • (v + z)) ∂ν) ≤
      (ν.real (closedBall (0:W) 1) + A) * t ^ (-(Module.finrank ℝ W : ℝ) / q) :=
  integral_scale_on ν (isCompact_closedBall _ _) hd hg hn hq cap ht maps

end Kahler.Morrey
