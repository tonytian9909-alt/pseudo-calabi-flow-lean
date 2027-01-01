module

public import Kahler.CoordinateDensity
public import Kahler.DenseCompletion

/-! # The weak and strong spaces as completions of smooth representatives

The norms are the induced coordinate norms. The strong-to-weak inclusion
extends the identity on the underlying smooth functions.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover
open Little UniformSpace

variable {I κ X E F : Type*} [Fintype I] [MetricSpace X] [CompactSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {a : ComplexCover I κ X} {ι : E →L[ℝ] F} {r : Realization X F}
  (lip : ∀ i, ChartBiLip (a.e i))

section Weak
variable [CompleteSpace F] (r : Realization X F)

def weakCompletion : Completion ↥(a.smoothSubspace r.ev) ≃ₗᵢ[ℝ] F :=
  denseCompletion _ (weak_smooth_dense lip r)

@[simp] theorem weakCompletion_coe (u : a.smoothSubspace r.ev) :
    weakCompletion lip r u = (u : F) :=
  denseCompletion_coe _ _ _

end Weak

namespace Coordinates
variable [Fintype κ] (c : Coordinates a ι r) [CompleteSpace E]

def strongCompletion :
    Completion ↥(a.smoothSubspace (fun x => (r.ev x).comp ι)) ≃ₗᵢ[ℝ] E :=
  denseCompletion _ (c.strong_smooth_dense lip)

@[simp] theorem strongCompletion_coe (u : a.smoothSubspace (fun x => (r.ev x).comp ι)) :
    c.strongCompletion lip u = (u : E) :=
  denseCompletion_coe _ _ _

def smoothInclusion (a : ComplexCover I κ X) (r : Realization X F) (ι : E →L[ℝ] F) :
    a.smoothSubspace (fun x => (r.ev x).comp ι) →L[ℝ] a.smoothSubspace r.ev :=
  (ι.comp (a.smoothSubspace _).subtypeL).codRestrict (a.smoothSubspace r.ev) fun u => u.property

theorem completion_commute [CompleteSpace F]
    (u : Completion ↥(a.smoothSubspace (fun x => (r.ev x).comp ι))) :
    weakCompletion lip r ((smoothInclusion a r ι).completion u) = ι (c.strongCompletion lip u) := by
  induction u using Completion.induction_on with
  | hp =>
    exact isClosed_eq ((weakCompletion lip r).continuous.comp (smoothInclusion a r ι).completion.continuous)
      (ι.continuous.comp (c.strongCompletion lip).continuous)
  | ih u =>
    rw [ContinuousLinearMap.completion_apply_coe, weakCompletion_coe, strongCompletion_coe]
    rfl

end Coordinates
end Kahler.ComplexCover

