module

public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-! # Inverting an operator with a one-dimensional defect

The domain normalization p and range obstruction m may be different.
A point value and a volume average are two useful choices for p.
-/
@[expose] public section
namespace Kahler
open Function

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace E] [CompleteSpace F]

theorem isInvertible_of_rankOne {L : E →L[ℝ] F} {m : F →L[ℝ] ℝ}
    {p : E →L[ℝ] ℝ} {e : E} {a : F} (hp : p e = 1)
    (unit : m a = 1) (zero : L e = 0)
    (ker : ∀ v, L v = 0 → ∃ t : ℝ, v = t • e)
    (null : ∀ v, m (L v) = 0)
    (onto : ∀ f, m f = 0 → ∃ v, L v = f) :
    (L + (ContinuousLinearMap.toSpanSingleton ℝ a).comp p).IsInvertible := by
  let A := L + (ContinuousLinearMap.toSpanSingleton ℝ a).comp p
  have eq (v) : A v = L v + p v • a := rfl
  have read (v) : m (A v) = p v := by
    rw [eq, map_add, null, map_smul, unit, smul_eq_mul, mul_one, zero_add]
  have inj : Injective A := by
    intro v w h
    have he : p v = p w := by rw [← read, h, read]
    rw [eq, eq, he] at h
    obtain ⟨t,ht⟩ := ker (v - w) (by rw [map_sub, add_right_cancel h, sub_self])
    have ht' := congrArg p ht
    rw [map_sub, he, sub_self, map_smul, hp, smul_eq_mul, mul_one] at ht'
    exact sub_eq_zero.mp (ht.trans (by rw [← ht', zero_smul]))
  have surj : Surjective A := by
    intro f
    obtain ⟨v,hv⟩ := onto (f - m f • a) (by
      rw [map_sub, map_smul, unit, smul_eq_mul, mul_one, sub_self])
    refine ⟨v + (m f - p v) • e, ?_⟩
    rw [eq, map_add, map_smul, zero, smul_zero, add_zero, hv,
      map_add, map_smul, hp, smul_eq_mul, mul_one, add_sub_cancel, sub_add_cancel]
  exact ⟨ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr inj)
    (LinearMap.range_eq_top.mpr surj), rfl⟩

end Kahler
