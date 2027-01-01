module

public import Kahler.HolderSpaces.JetNorm
public import Kahler.HolderSpaces.LittleRealization

/-! # Strong and weak coordinates on the same finite atlas

An equivalent norm may be used on either space. The inclusion in those
coordinates must forget exactly the derivative fields.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover
open Little Function

variable {I κ X E F : Type*} [Fintype I] [Fintype κ] [MetricSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

structure Coordinates (a : ComplexCover I κ X) (ι : E →L[ℝ] F) (r : Realization X F) where
  pieces : a.Partition
  equiv : E ≃L[ℝ] pieces.Strong r.β
  commute : ∀ v, pieces.inclusion r.β (equiv v) = r.equiv (ι v)

namespace Coordinates
variable {a : ComplexCover I κ X} {ι : E →L[ℝ] F} {r : Realization X F}
  (c : Coordinates a ι r)

include c in
theorem injective : Injective ι := by
  intro u v h
  apply c.equiv.injective
  apply c.pieces.inclusion_injective r.β
  rw [c.commute, h, c.commute]

theorem ev (v : E) (x : X) :
    Little.ev x (c.pieces.inclusion r.β (c.equiv v)) = r.ev x (ι v) := by
  rw [c.commute]
  rfl

include c in
theorem regular (v : E) : a.Twice (fun x => r.ev x (ι v)) := by
  have h := c.pieces.twice_strong (c.equiv v)
  rw [c.commute] at h
  exact h

/-- The canonical pair needs no norm comparison. -/
def canonical [CompactSpace X] (w : a.Partition) {β : ℝ} (hb : 0 < β) (lt : β < 1) :
    Coordinates (E := w.Strong β) a (w.inclusion β) (Realization.canonical X hb lt) :=
  ⟨w, ContinuousLinearEquiv.refl ℝ _, fun _ => rfl⟩

end Coordinates
end Kahler.ComplexCover
