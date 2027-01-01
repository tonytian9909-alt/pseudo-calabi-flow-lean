module

public import Kahler.CoordinateJet
public import Kahler.InverseJet
import Mathlib.Tactic.NormNum

/-! # The first two real derivatives on a compact chart piece

The derivatives are taken in the open chart before restricting to the
compact piece. No condition on the interior of the piece is needed.
-/
@[expose] public section
namespace Kahler.ComplexCover.Coordinates
open Little Filter
open scoped Topology

variable {I κ X E F : Type*} [Fintype I] [Fintype κ] [MetricSpace X] [CompactSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {a : ComplexCover I κ X} {ι : E →L[ℝ] F} {r : Realization X F}
  (c : Coordinates a ι r)
local notation "W" => (I → ℂ)

include c in
theorem derivativePair {i : κ} {D : Set W} [CompactSpace ↥D] (sub : D ⊆ (a.e i).source) :
    ∃ T : E →L[ℝ] Space r.β ↥D (DerivativePair W ℝ), ∀ u, ∀ z : D,
      Little.ev z (T u) = (fderiv ℝ (fun y => r.ev (a.e i y) (ι u)) z.val,
        fderiv ℝ (fderiv ℝ (fun y => r.ev (a.e i y) (ι u))) z.val) := by
  let f (u : E) (y : W) := r.ev (a.e i y) (ι u)
  let field (u : E) (y : W) := (fderiv ℝ (f u) y, fderiv ℝ (fderiv ℝ (f u)) y)
  have jet (u : E) {y : W} (hy : y ∈ (a.e i).source) : JetFamilyAt r.β f u y :=
    c.chartJet u hy
  have data (u : E) (y : W) (hy : y ∈ D) : FamilyAt r.β field u y := by
    have j := jet u (sub hy)
    exact ⟨j.first.value.prodMk_nhds j.second.value, j.first.inc.prodMk_nhds j.second.inc⟩
  obtain ⟨T,ct,eval⟩ := exists_continuous_family_on data
  have reg (u : E) {y : W} (hy : y ∈ (a.e i).source) : ContDiffAt ℝ 2 (f u) y :=
    (jet u hy).regular.self_of_nhds
  have d (u : E) {y : W} (hy : y ∈ (a.e i).source) :=
    ((reg u hy).differentiableAt (by norm_num)).hasFDerivAt
  have d₂ (u : E) {y : W} (hy : y ∈ (a.e i).source) :=
    (((reg u hy).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  refine ⟨{ toFun := T, map_add' := ?_, map_smul' := ?_, cont := ct }, eval⟩
  · intro u v
    have add {y : W} (hy : y ∈ (a.e i).source) :
        fderiv ℝ (f (u + v)) y = fderiv ℝ (f u) y + fderiv ℝ (f v) y :=
      (((d u hy).add (d v hy)).congr_of_eventuallyEq
        (Eventually.of_forall fun x => by simp [f])).fderiv
    refine Little.sep _ _ fun z => ?_
    have hz := sub z.property
    rw [map_add, eval, eval, eval]
    exact Prod.ext (add hz) (((d₂ u hz).add (d₂ v hz)).congr_of_eventuallyEq
      (((a.e i).open_source.eventually_mem hz).mono fun _ hy => add hy)).fderiv
  · intro k u
    have smul {y : W} (hy : y ∈ (a.e i).source) :
        fderiv ℝ (f (k • u)) y = k • fderiv ℝ (f u) y :=
      (((d u hy).const_smul k).congr_of_eventuallyEq
        (Eventually.of_forall fun x => by simp [f])).fderiv
    refine Little.sep _ _ fun z => ?_
    have hz := sub z.property
    rw [RingHom.id_apply, map_smul, eval, eval]
    exact Prod.ext (smul hz) (((d₂ u hz).const_smul k).congr_of_eventuallyEq
      (((a.e i).open_source.eventually_mem hz).mono fun _ hy => smul hy)).fderiv

end Kahler.ComplexCover.Coordinates
