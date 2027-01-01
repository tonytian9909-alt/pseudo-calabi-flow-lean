module

public import Kahler.CoverVolume
import Mathlib.Tactic.Linarith

/-! # Uniform coordinate neighborhoods for local peak functions

The coordinate norm is the supremum norm, so the chosen balls are
polydiscs. Only a finite subcover of their images is used to choose
the density bounds and the common radius in the ambient metric.
-/
@[expose] public section
namespace Kahler.ComplexCover
open Metric Set

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X]
  {a : ComplexCover ι κ X}

/-- The density and its reciprocal are controlled on a closed coordinate
ball inside the source, even when the full chart has no such bound. -/
private theorem Potential.peak_chart (b : a.Potential) (x : X) :
    ∃ R M : ℝ, 0 < R ∧ R ≤ 1 ∧ 0 < M ∧
      closedBall (a.point x) R ⊆ (a.e (a.index x)).source ∧
      ∀ y ∈ ball (a.point x) R, (b.density (a.index x) y)⁻¹ ≤ M ∧
        b.density (a.index x) y ≤ M := by
  obtain ⟨r,hr,inside⟩ := nhds_basis_closedBall.mem_iff.mp
    ((a.e _).open_source.mem_nhds (a.point_mem x))
  let R := min r 1
  have pos : 0 < R := lt_min hr zero_lt_one
  have sub : closedBall (a.point x) R ⊆ (a.e (a.index x)).source :=
    (closedBall_subset_closedBall (min_le_left _ _)).trans inside
  have h := (b.continuous_density (a.index x)).mono sub
  have hp := fun y hy => b.density_pos (a.index x) y (sub hy)
  obtain ⟨M,cap⟩ := (isCompact_closedBall (a.point x) R).bddAbove_image
    (h.add (h.inv₀ (fun y hy => (hp y hy).ne')))
  refine ⟨R,max M 1,pos,min_le_right _ _,zero_lt_one.trans_le (le_max_right _ _),
    sub,fun y hy => ?_⟩
  have mem := ball_subset_closedBall hy
  have bound := (cap (mem_image_of_mem _ mem)).trans (le_max_left M 1)
  exact ⟨(le_add_of_nonneg_left (hp y mem).le).trans bound,
    (le_add_of_nonneg_right (inv_pos.mpr (hp y mem)).le).trans bound⟩

variable [CompactSpace X] [Nonempty X]

/-- The point q need not be the center of its coordinate polydisc.
Its entire closed ambient ball of radius 2U lies in the image. -/
theorem Potential.peak_charts (b : a.Potential) :
    ∃ U m : ℝ, 0 < U ∧ 0 < m ∧ ∀ q : X, ∃ (i : κ) (z : ι → ℂ) (R : ℝ),
      0 < R ∧ R ≤ 1 ∧ closedBall z R ⊆ (a.e i).source ∧
      (∀ y ∈ ball z R, 1 ≤ m * b.density i y ∧ b.density i y ≤ m) ∧
      closedBall q (2*U) ⊆ (a.e i) '' ball z R := by
  choose R M hr small hp sub cap using b.peak_chart
  let V (x : X) := a.e (a.index x) '' ball (a.point x) (R x)
  have op (x : X) : IsOpen (V x) :=
    (a.e _).isOpen_image_of_subset_source isOpen_ball (ball_subset_closedBall.trans (sub x))
  obtain ⟨s,cover⟩ := isCompact_univ.elim_finite_subcover V op
    (fun x _ => mem_iUnion.mpr ⟨x,a.point x,mem_ball_self (hr x),a.point_eq x⟩)
  have finite : univ ⊆ ⋃ x : s, V x.val := by rw [iUnion_subtype]; exact cover
  obtain ⟨δ,hδ,fit⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun x : s => op x.val) finite
  obtain ⟨x,_⟩ := fit (Classical.arbitrary X) (mem_univ _)
  obtain ⟨y,_,largest⟩ := s.exists_max_image M ⟨x.val,x.property⟩
  refine ⟨δ/4,M y,by linarith only [hδ],hp y,fun q => ?_⟩
  obtain ⟨j,inside⟩ := fit q (mem_univ _)
  refine ⟨a.index j.val,a.point j.val,R j.val,hr _,small _,sub _,fun z hz => ?_,
    (closedBall_subset_ball (by linarith only [hδ] : 2*(δ/4) < δ)).trans inside⟩
  have positive := b.density_pos _ _ (sub j.val (ball_subset_closedBall hz))
  obtain ⟨lo,hi⟩ := cap j.val z hz
  exact ⟨(inv_le_iff_one_le_mul₀ positive).mp (lo.trans (largest _ j.property)),
    hi.trans (largest _ j.property)⟩

end Kahler.ComplexCover
