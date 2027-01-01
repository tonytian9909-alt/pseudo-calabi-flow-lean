module

public import Kahler.HolderSpaces.ClassicalHolderEmbedding
public import Kahler.RechartDescent
import Kahler.Parabolic.SchauderCoordinates
import Kahler.HolderSpaces.JetFamilyComp

/-! # Ordinary Hölder initial data on the original atlas

The input may be checked on compact subsets of the original charts.
A ball refinement only changes coordinates by an affine map. Pulling
back the Hessian therefore uses two copies of the linear part, with no
derivatives of higher order and no loss in the Hölder exponent.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover
open Set Schauder

private theorem affine_second {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : E) (L : E →L[ℝ] E) {f : E → ℝ} {x : E}
    (reg : ContDiffAt ℝ 2 f (c + L x)) :
    fderiv ℝ (fderiv ℝ (f ∘ (fun z => c + L z))) x =
      pullHess L (fderiv ℝ (fderiv ℝ f) (c + L x)) := by
  have d : ContDiffAt ℝ 2 (fun z => c + L z) x := contDiffAt_const.add L.contDiff.contDiffAt
  have eq : fderiv ℝ (fun z => c + L z) = fun _ => L :=
    funext fun y => ((L.hasFDerivAt (x := y)).const_add c).fderiv
  rw [Little.second_comp (g := fun z => c + L z) (x := x) reg d, eq,
    fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add]
  rfl

variable {ι κ X : Type*} [Fintype ι] [MetricSpace X]
  {a : ComplexCover ι κ X} {α : ℝ} {f : X → ℝ}
local notation "W" => (ι → ℂ)

/-- Classical local C²ᐧα regularity. No background distance or choice
of partition enters the definition. -/
def ChartC2Holder (a : ComplexCover ι κ X) (α : ℝ) (f : X → ℝ) : Prop :=
  a.Twice f ∧ ∀ i, ∀ K : Set W, IsCompact K → K ⊆ (a.e i).source →
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ K, ∀ y ∈ K,
      ‖fderiv ℝ (fderiv ℝ (f ∘ a.e i)) x - fderiv ℝ (fderiv ℝ (f ∘ a.e i)) y‖ ≤
        M * dist x y ^ α

variable [CompactSpace X]

theorem ChartC2Holder.onBalls (h : a.ChartC2Holder α f) (ha : 0 < α)
    (w : a.ballRefinement.Partition) : w.ChartHolder α f := by
  refine ⟨a.ballRechart.twice h.1, fun i => ?_⟩
  let p := i.val
  let j := a.index p
  let e := a.centerMap p
  let L := (a.chartScale p : ℂ) • ContinuousLinearMap.id ℝ W
  have src (x : w.piece i) : e x ∈ (a.e j).source :=
    a.ballRechart.mem (w.piece_subset i x.property)
  have inside : e '' w.piece i ⊆ (a.e j).source := image_subset_iff.mpr fun y hy => src ⟨y,hy⟩
  obtain ⟨M, hm, cap⟩ := h.2 j _ ((w.piece_compact i).image e.continuous) inside
  let H := fderiv ℝ (fderiv ℝ (f ∘ a.e j))
  have eq (x : w.piece i) : w.secondField f i x = pullHess L (H (e x)) :=
    affine_second (a.point p) L ((h.1 j).contDiffAt ((a.e j).open_source.mem_nhds (src x)))
  refine ⟨‖pullHess L‖ * (M * ‖L‖ ^ α), by positivity, fun x y => ?_⟩
  have scale : dist (e x) (e y) ≤ ‖L‖ * dist x y := by
    change dist (a.point p + L x) (a.point p + L y) ≤ _
    rw [dist_add_left]
    exact L.lipschitzWith.dist_le_mul x y
  have up := Real.rpow_le_rpow dist_nonneg scale ha.le
  rw [Real.mul_rpow (norm_nonneg _) dist_nonneg] at up
  have bound : ‖H (e x) - H (e y)‖ ≤ M * dist (e x) (e y) ^ α :=
    cap _ (mem_image_of_mem _ x.property) _ (mem_image_of_mem _ y.property)
  rw [eq, eq, ← map_sub, mul_assoc, mul_assoc]
  exact ((pullHess L).le_opNorm _).trans (mul_le_mul_of_nonneg_left
    (bound.trans (mul_le_mul_of_nonneg_left up hm)) (norm_nonneg _))

end Kahler.ComplexCover
