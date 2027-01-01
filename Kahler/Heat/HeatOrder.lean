module

public import Kahler.Heat.HeatPath
import Kahler.Parabolic.ParabolicExtrema
import Mathlib.Tactic.Linarith

/-! # Classical heat paths and preservation of positivity

The minimum argument only tests the equation at positive times.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open Set Filter

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X]
  {a : ComplexCover ι κ X} {k : a.Potential} {u : ℝ → C(X, ℝ)}

/-- A negative value would persist after adding a sufficiently small
positive linear function of time. Its minimum contradicts the heat equation. -/
theorem HeatPath.nonneg [CompactSpace X] (hu : k.HeatPath u) (pos : ∀ x, 0 ≤ u 0 x)
    {t : ℝ} (ht : 0 ≤ t) (x : X) : 0 ≤ u t x := by
  rcases ht.eq_or_lt with rfl | h
  · exact pos x
  by_contra! neg
  obtain ⟨ε,hε,small⟩ := exists_between (div_pos (neg_pos.mpr neg) h)
  have last := (lt_div_iff₀ h).mp small
  let g (p : ℝ × X) := u p.1 p.2 + ε * p.1
  have gc : ContinuousOn g (Icc 0 t ×ˢ univ) :=
    (hu.cont.mono (prod_mono Icc_subset_Ici_self Subset.rfl)).add
      (continuous_const.mul continuous_fst).continuousOn
  obtain ⟨⟨s,y⟩,⟨hs,_⟩,hm⟩ := (isCompact_Icc.prod isCompact_univ).exists_isMinOn
    ⟨(t,x),right_mem_Icc.mpr h.le,mem_univ _⟩ gc
  change s ∈ Icc (0:ℝ) t at hs
  have min_at (r) (hr : r ∈ Icc (0:ℝ) t) (z : X) : u s y + ε * s ≤ u r z + ε * r :=
    hm (a := (r,z)) ⟨hr,mem_univ z⟩
  have hpos : 0 < s := by
    refine hs.1.lt_of_ne ?_
    intro eq
    have cmp := min_at t (right_mem_Icc.mpr h.le) x
    rw [← eq] at cmp
    linarith only [pos y,cmp,last]
  have dt := time_nonpos_of_min (show s ∈ Ioc (0:ℝ) t from ⟨hpos,hs.2⟩)
    (((hu.time s hpos y).add ((hasDerivAt_id' s).const_mul ε)).hasDerivWithinAt)
    (fun r hr => min_at r hr y)
  have dx := k.laplacian_nonneg_of_isLocalMin (hu.space s hpos)
    (x := y) (Eventually.of_forall fun z => le_of_add_le_add_right (min_at s hs z))
  linarith only [dx,dt,hε]

end Kahler.ComplexCover.Potential
