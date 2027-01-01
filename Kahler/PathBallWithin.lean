module

public import Mathlib.Geometry.Manifold.Riemannian.PathELength

/-! # Intrinsic open balls in a region

Every initial segment of a short path has length bounded by that of
the whole path. Thus a region containing the ambient open ball also
contains every path of length below the radius starting at its center.
-/
@[expose] public section
namespace Kahler
open Set Manifold
open scoped Manifold ENNReal

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [∀ x : M, ENorm (TangentSpace I x)]

variable (I) in
/-- The endpoints of C¹ paths from x of length strictly less than r
whose entire image on the unit interval is contained in U. -/
def pathBallWithin (U : Set M) (x : M) (r : ℝ≥0∞) : Set M :=
  {y | ∃ γ : ℝ → M, γ 0 = x ∧ γ 1 = y ∧ ContMDiffOn 𝓘(ℝ) I 1 γ (Icc 0 1) ∧
    pathELength I γ 0 1 < r ∧ MapsTo γ (Icc 0 1) U}

variable {U : Set M} {x : M} {r : ℝ≥0∞}

theorem pathBallWithin_subset_region : pathBallWithin I U x r ⊆ U := by
  rintro _ ⟨γ,_,rfl,_,_,inside⟩
  exact inside (right_mem_Icc.mpr zero_le_one)

variable [∀ x : M, ENormSMulClass ℝ (TangentSpace I x)]

theorem pathBallWithin_subset :
    pathBallWithin I U x r ⊆ {y | riemannianEDist I x y < r} := by
  rintro _ ⟨γ,hx,hy,reg,short,_⟩
  exact (riemannianEDist_le_pathELength reg hx hy zero_le_one).trans_lt short

theorem pathBallWithin_eq (h : {y | riemannianEDist I x y < r} ⊆ U) :
    pathBallWithin I U x r = {y | riemannianEDist I x y < r} := by
  refine Subset.antisymm pathBallWithin_subset fun y hy => ?_
  change riemannianEDist I x y < r at hy
  obtain ⟨γ,hx,hy,reg,short⟩ := exists_lt_of_riemannianEDist_lt hy
  refine ⟨γ,hx,hy,reg,short,fun t ht => h ?_⟩
  have first := reg.mono (Icc_subset_Icc le_rfl ht.2)
  exact (riemannianEDist_le_pathELength first hx rfl ht.1).trans_lt
    ((pathELength_mono le_rfl ht.2).trans_lt short)

end Kahler
