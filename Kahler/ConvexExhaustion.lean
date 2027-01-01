module

public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Module.Convex

/-! # Exhaustion by a sum of reciprocal defining functions

For a bounded convex set cut out by finitely many strict inequalities
gᵢ > 0 with concave gᵢ, every sublevel of ∑ 1/gᵢ stays away from all
faces simultaneously. No boundary differentiability is needed.
-/
@[expose] public section
namespace Kahler
open Metric Set
open scoped ContDiff

variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E}

theorem convexOn_inv_of_concaveOn {f : E → ℝ} (cv : ConcaveOn ℝ U f)
    (pos : ∀ x ∈ U, 0 < f x) : ConvexOn ℝ U (fun x => (f x)⁻¹) := by
  have inv : ConvexOn ℝ (Ioi (0 : ℝ)) (fun x => x⁻¹) := by
    simpa using (convexOn_zpow (𝕜 := ℝ) (-1))
  refine ⟨cv.1, ?_⟩
  intro x hx y hy a b ha hb hab
  have hp := pos x hx
  have hq := pos y hy
  have mem := (convex_Ioi (0 : ℝ)) (show f x ∈ Ioi 0 from hp)
    (show f y ∈ Ioi 0 from hq) ha hb hab
  exact (inv_anti₀ (show 0 < _ from mem) (cv.2 hx hy ha hb hab)).trans
    (inv.2 hp hq ha hb hab)

/-- A smooth convex exhaustion of a bounded finite intersection. -/
theorem reciprocal_exhaustion [Fintype I] [ProperSpace E] (g : I → E → ℝ)
    (bounded : Bornology.IsBounded U) (cv : Convex ℝ U)
    (dom : ∀ x, x ∈ U ↔ ∀ i, 0 < g i x) (ct : ∀ i, Continuous (g i))
    (sm : ∀ i, ContDiffOn ℝ ∞ (g i) U) (cc : ∀ i, ConcaveOn ℝ U (g i)) :
    let ρ (x : E) := ∑ i, (g i x)⁻¹
    ContDiffOn ℝ ∞ ρ U ∧ ConvexOn ℝ U ρ ∧
      ∀ c : ℝ, IsCompact {x | x ∈ U ∧ ρ x ≤ c} := by
  intro ρ
  have pos (x) (hx : x ∈ U) (i) := (dom x).mp hx i
  have reg : ContDiffOn ℝ ∞ ρ U :=
    ContDiffOn.sum fun i _ => (sm i).inv fun x hx => (pos x hx i).ne'
  refine ⟨reg, ⟨cv, ?_⟩, ?_⟩
  · intro x hx y hy a b ha hb hab
    unfold ρ
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ =>
      (convexOn_inv_of_concaveOn (cc i) (fun z hz => pos z hz i)).2 hx hy ha hb hab
  intro c
  let d := max 1 c
  have hd : 0 < d := lt_of_lt_of_le one_pos (le_max_left _ _)
  let K := ⋂ i, {x | d⁻¹ ≤ g i x}
  have closed : IsClosed K := isClosed_iInter fun i => isClosed_le continuous_const (ct i)
  have sub : K ⊆ U := fun x hx =>
    (dom x).mpr fun i => (inv_pos.mpr hd).trans_le (mem_iInter.mp hx i)
  have eq : {x | x ∈ U ∧ ρ x ≤ c} = {x | x ∈ K ∧ ρ x ≤ c} := by
    ext x
    refine ⟨fun ⟨hx,le⟩ => ⟨mem_iInter.mpr fun i => ?_,le⟩,fun h => ⟨sub h.1,h.2⟩⟩
    have gt : (g i x)⁻¹ ≤ ρ x := Finset.single_le_sum
      (f := fun j => (g j x)⁻¹) (fun j _ => (inv_pos.mpr (pos x hx j)).le)
      (Finset.mem_univ i)
    exact (inv_le_comm₀ hd (pos x hx i)).mpr (gt.trans (le.trans (le_max_right 1 c)))
  rw [eq]
  exact isCompact_iff_isClosed_bounded.mpr
    ⟨closed.isClosed_le (reg.continuousOn.mono sub) continuousOn_const,
      bounded.subset (fun _ h => sub h.1)⟩

end Kahler
