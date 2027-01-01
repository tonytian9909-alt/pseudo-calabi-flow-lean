module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.Algebra.Module.Equiv.Prod

/-! # Splitting off a constant with a varying mean

The fixed functional p chooses representatives modulo the constant e.
The scalar coordinate can instead be measured by any m with m e = 1.
A change of variables preserving e acts on the representatives even
when it preserves neither functional.
-/
@[expose] public section
noncomputable section
namespace Kahler.ConstantSplitting
open ContinuousLinearMap

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {e : F} {p m : F →L[ℝ] ℝ} (hp : p e = 1) (hm : m e = 1)

include hp in
theorem rightInverse : Function.RightInverse (toSpanSingleton ℝ e) p := by
  intro t
  rw [toSpanSingleton_apply, map_smul, hp, smul_eq_mul, mul_one]

/-- Representatives modulo the line spanned by e, with fixed p-mean zero. -/
def projection : F →L[ℝ] p.ker :=
  p.projKerOfRightInverse (toSpanSingleton ℝ e) (rightInverse hp)

theorem projection_val (v : F) : (projection hp v : F) = v - p v • e := rfl

@[simp] theorem projection_subtype (v : p.ker) : projection hp v = v :=
  p.projKerOfRightInverse_apply_idem _ _ v

theorem projection_surjective : Function.Surjective (projection hp) :=
  fun v => ⟨v, projection_subtype hp v⟩

@[simp] theorem projection_smul (k : ℝ) : projection hp (k • e) = 0 :=
  p.projKerOfRightInverse_comp_inv (toSpanSingleton ℝ e) (rightInverse hp) k

@[simp] theorem projection_const : projection hp e = 0 := by
  simpa only [one_smul] using projection_smul hp 1

theorem projection_eq_zero_iff (v : F) :
    projection hp v = 0 ↔ ∃ k : ℝ, v = k • e := by
  constructor
  · intro h
    exact ⟨p v, sub_eq_zero.mp (congrArg Subtype.val h)⟩
  · rintro ⟨k,rfl⟩
    exact projection_smul hp k

variable (T : F ≃L[ℝ] F) (hT : T e = e)

include hT in
theorem projection_map_projection (v : F) :
    projection hm (T (projection hp v)) = projection hm (T v) := by
  rw [projection_val, map_sub, map_smul, hT, map_sub, projection_smul, sub_zero]

/-- Change representatives and coordinates at once. Applying the inverse
change followed by the original projection recovers the initial vector. -/
def transport : p.ker ≃L[ℝ] m.ker :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    ((projection hm).comp (T.toContinuousLinearMap.comp p.ker.subtypeL))
    ((projection hp).comp (T.symm.toContinuousLinearMap.comp m.ker.subtypeL))
    (by
      apply ContinuousLinearMap.ext
      intro v
      change projection hm (T (projection hp (T.symm v))) = v
      rw [projection_map_projection hp hm T hT, T.apply_symm_apply, projection_subtype])
    (by
      apply ContinuousLinearMap.ext
      intro v
      change projection hp (T.symm (projection hm (T v))) = v
      rw [projection_map_projection hm hp T.symm (T.symm_apply_eq.mpr hT.symm),
        T.symm_apply_apply, projection_subtype])

def induced : p.ker ≃L[ℝ] p.ker := transport hp hp T hT

theorem induced_apply (v : p.ker) : induced hp T hT v = projection hp (T v) := rfl

@[simp] theorem induced_projection (v : F) :
    induced hp T hT (projection hp v) = projection hp (T v) :=
  projection_map_projection hp hp T hT v

@[simp] theorem induced_symm_projection (v : F) :
    (induced hp T hT).symm (projection hp v) = projection hp (T.symm v) :=
  projection_map_projection hp hp T.symm (T.symm_apply_eq.mpr hT.symm) v

@[simp] theorem induced_refl :
    induced hp (ContinuousLinearEquiv.refl ℝ F) rfl = ContinuousLinearEquiv.refl ℝ p.ker :=
  ContinuousLinearEquiv.ext (funext fun v => projection_subtype hp v)

theorem induced_trans (S : F ≃L[ℝ] F) (hS : S e = e) :
    (induced hp T hT).trans (induced hp S hS) =
      induced hp (T.trans S) ((congrArg S hT).trans hS) := by
  apply ContinuousLinearEquiv.ext
  funext v
  exact induced_projection hp S hS (T v)

/-- Split using the moving functional m and identify its kernel with
the fixed target by changing representatives. -/
def split : F ≃L[ℝ] p.ker × ℝ :=
  let s := ContinuousLinearEquiv.equivOfRightInverse m (toSpanSingleton ℝ e) (rightInverse hm)
  let change := transport hm hp (ContinuousLinearEquiv.refl ℝ F) rfl
  (s.trans (ContinuousLinearEquiv.prodComm ℝ ℝ m.ker)).trans
    (change.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ))

@[simp] theorem split_apply (v : F) : split hp hm v = (projection hp v, m v) := by
  exact Prod.ext (projection_map_projection hm hp (ContinuousLinearEquiv.refl ℝ F) rfl v) rfl

@[simp] theorem split_symm_projection (v : F) :
    (split hp hm).symm (projection hp v, 0) = v - m v • e := by
  apply (split hp hm).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, split_apply, map_sub, projection_smul, sub_zero,
    map_sub, map_smul, hm, smul_eq_mul, mul_one, sub_self]

end Kahler.ConstantSplitting
