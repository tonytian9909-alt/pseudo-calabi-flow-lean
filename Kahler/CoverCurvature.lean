module

public import Kahler.CompactCover
public import Kahler.CompactBisectional
public import Kahler.CompactRicci

/-! # Uniform curvature bounds for a fixed metric on a compact cover

The choice of the second metric, hence of the pointwise diagonalizing
basis, comes after the constants. No continuity of that choice is used.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open Set
open scoped ComplexOrder

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M] [CompactSpace M]
  {a : ComplexCover ι κ M} (b : a.Potential)

/-- A lower bound on the entire curvature form in each coordinate
direction, as required for the gradient estimate. -/
theorem uniform_curvature :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (u : a.Potential) x, (b.frame u x).curvatureLower B := by
  obtain ⟨B, hb, h⟩ := a.uniform_of_charts isCompact_univ
    (fun C x => ∀ u : a.Potential, (b.frame u x).curvatureLower C)
    (fun _ _ hc hk => b.bisectional_compact hc hk)
  exact ⟨B, hb, fun u x => h B le_rfl x (mem_univ _) u⟩

/-- The diagonal entries suffice for the inverse trace. -/
theorem uniform_bisectional :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (u : a.Potential) x j k, -B ≤ (b.frame u x).R j k := by
  obtain ⟨B, hb, h⟩ := b.uniform_curvature
  exact ⟨B, hb, fun u x => (b.frame u x).R_lower (h u x)⟩

/-- Domination of the background Ricci form in every moving frame. -/
theorem uniform_ricci :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : a.Potential) x, let s := u.frame b x
      (s.ricci s.g + (C : ℂ) • s.g 0).PosSemidef ∧
      ((C : ℂ) • s.g 0 - s.ricci s.g).PosSemidef := by
  obtain ⟨C, hc, h⟩ := a.uniform_of_charts isCompact_univ
    (fun D x => ∀ u : a.Potential, let s := u.frame b x
      (s.ricci s.g + (D : ℂ) • s.g 0).PosSemidef ∧
      ((D : ℂ) • s.g 0 - s.ricci s.g).PosSemidef)
    (fun _ _ hk hs => b.ricci_compact hk hs)
  exact ⟨C, hc, fun u x => h C le_rfl x (mem_univ _) u⟩

end Kahler.ComplexCover.Potential
