module

public import LCMA.ContinuousResolvent
public import Kahler.ResolventPair
import Mathlib.Tactic.Ring

/-! # Comparing the LCMA resolvent at two scales

All powers act on the original background probability. The two-scale
identity follows by transposition, so it holds even when neither output
is known to be twice differentiable. The pointwise identities follow by
injectivity of the inclusion of continuous functions into L².
-/
@[expose] public section
noncomputable section
namespace LCMA
open Kahler Kahler.ComplexCover MeasureTheory
open scoped RealInnerProductSpace

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover ι κ X} {b : a.Potential} {g : b.SameClass} {t s : ℝ}
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
  {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  (p : SlicePoisson g E Y) (ht : 0 < t) (hs : 0 < s)

local notation "H" => Lp ℝ 2 (b.probability ν)
local notation "J" => ContinuousMap.toLp 2 (b.probability ν) ℝ
local notation "T" => l2Resolvent w ν p ht
local notation "S" => l2Resolvent w ν p hs
local notation "U" => continuousResolvent w ν p ht
local notation "V" => continuousResolvent w ν p hs

theorem l2Resolvent_identity (f : H) :
    t • T f - s • S f = (t-s) • T (S f) := by
  rw [← map_smul T (t-s), ← weakApprox_iff_eq]
  intro ξ
  have small := l2Resolvent_weak w ν p hs f ξ
  rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right, l2Resolvent_weak w ν p ht f ξ]
  rw [b.shiftedL2_apply, inner_sub_left, real_inner_smul_left] at small ⊢
  rw [← small]
  ring

theorem l2Resolvent_commute : Commute T S := by
  by_cases e : t = s
  · subst s
    exact Commute.refl _
  apply ContinuousLinearMap.ext
  intro f
  rw [mul_apply_eq_comp, mul_apply_eq_comp]
  apply smul_right_injective H (sub_ne_zero.mpr e)
  dsimp only
  rw [← l2Resolvent_identity, ← neg_sub s t, neg_smul, ← l2Resolvent_identity, neg_sub]

theorem l2Resolvent_pair (hst : s ≤ t) : ResolventPair T S t s := by
  refine ⟨?_,hs,hst,l2Resolvent_mono w ν p ht,l2Resolvent_mono w ν p hs,
    l2Resolvent_identity w ν p ht hs⟩
  constructor
  intro c hc f g le
  rw [← Lp.coeFn_le] at le ⊢
  filter_upwards [Lp.coeFn_smul c f,Lp.coeFn_smul c g,le] with x hx hy hxy
  rw [hx,hy]
  exact mul_le_mul_of_nonneg_left hxy hc

theorem continuousResolvent_identity (f : C(X, ℝ)) :
    t • U f - s • V f = (t-s) • U (V f) := by
  apply ContinuousMap.toLp_injective (p := 2) (𝕜 := ℝ) (b.probability ν)
  simp only [map_sub, map_smul, ← continuousResolvent_toLp]
  exact l2Resolvent_identity w ν p ht hs (J f)

theorem continuousResolvent_commute : Commute U V := by
  apply ContinuousLinearMap.ext
  intro f
  apply ContinuousMap.toLp_injective (p := 2) (𝕜 := ℝ) (b.probability ν)
  rw [mul_apply_eq_comp, mul_apply_eq_comp]
  simp only [← continuousResolvent_toLp]
  exact DFunLike.congr_fun (l2Resolvent_commute w ν p ht hs).eq (J f)

theorem continuousResolvent_pair (hst : s ≤ t) : ResolventPair U V t s :=
  ⟨⟨fun _ hc _ _ le x => mul_le_mul_of_nonneg_left (le x) hc⟩,hs,hst,
    continuousResolvent_mono w ν p ht,continuousResolvent_mono w ν p hs,
    continuousResolvent_identity w ν p ht hs⟩

/-- The iterates commute with passage to L², for every continuous datum. -/
theorem continuousResolvent_pow_toLp (m : ℕ) (f : C(X, ℝ)) :
    (T ^ m) (J f) = J ((U ^ m) f) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', pow_succ' U, mul_apply_eq_comp, mul_apply_eq_comp, ih,
      continuousResolvent_toLp]

end LCMA
