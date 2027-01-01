module

public import Kahler.CoordinateJet
import Mathlib.Tactic.NormNum

/-! # Spatial differential on a compact subset of any chart

Use the identity action to read the local jet, even when the compact
set meets several partition pieces. Only the spatial variable is
differentiated. The parameter is the strong coordinate itself.
-/
@[expose] public section
namespace Kahler.ComplexCover.Coordinates
open Little Filter

variable {I κ X E F : Type*} [Fintype I] [Fintype κ] [MetricSpace X] [CompactSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {a : ComplexCover I κ X} {ι : E →L[ℝ] F} {r : Realization X F}
  (c : Coordinates a ι r)
local notation "W" => (I → ℂ)

include c in
theorem gradient {i : κ} {D : Set W} [CompactSpace ↥D] (sub : D ⊆ (a.e i).source) :
    ∃ T : E →L[ℝ] Space r.β ↥D (W →L[ℝ] ℝ), ∀ u, ∀ z : D,
      Little.ev z (T u) = fderiv ℝ (fun y => r.ev (a.e i y) (ι u)) z.val := by
  let f (u : E) (z : W) := r.ev (a.e i z) (ι u)
  have jet (u : E) (z : W) (hz : z ∈ D) : JetFamilyAt r.β f u z :=
    c.chartJet u (sub hz)
  obtain ⟨T,ct,eval⟩ := exists_continuous_family_on (K := D) (f := fun u => fderiv ℝ (f u))
    (fun u z hz => (jet u z hz).first)
  have d (u : E) (z : D) : HasFDerivAt (f u) (Little.ev z (T u)) z.val := by
    rw [eval]
    exact ((jet u z z.property).regular.self_of_nhds.differentiableAt (by norm_num)).hasFDerivAt
  refine ⟨{ toFun := T, map_add' := ?_, map_smul' := ?_, cont := ct }, eval⟩
  · intro u v
    refine Little.sep _ _ fun z => ?_
    rw [eval, map_add]
    exact ((d u z).add (d v z)).congr_of_eventuallyEq
      (Eventually.of_forall fun y => by simp [f]) |>.fderiv
  · intro k u
    refine Little.sep _ _ fun z => ?_
    rw [eval, RingHom.id_apply, map_smul]
    exact ((d u z).const_smul k).congr_of_eventuallyEq
      (Eventually.of_forall fun y => by simp [f]) |>.fderiv

end Kahler.ComplexCover.Coordinates
