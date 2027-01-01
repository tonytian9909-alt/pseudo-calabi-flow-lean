module

public import Kahler.HolderSpaces.LittleAlgebra

/-! # Operator fields and continuous bilinear maps on closed subspaces -/
@[expose] public section
noncomputable section
namespace Kahler
open ContinuousLinearMap

variable {X E F G : Type*} [MetricSpace X] [CompactSpace X] {β : ℝ}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

def restrictBilinear (L : E →L[ℝ] F →L[ℝ] G) (s : Submodule ℝ E) (t : Submodule ℝ G)
    (h : ∀ u : s, ∀ v, L u v ∈ t) : s →L[ℝ] F →L[ℝ] t := by
  let T := LinearMap.mk₂ ℝ (fun u : s => fun v => (⟨L u v,h u v⟩ : t))
    (by intros; apply Subtype.ext; simp)
    (by intros; apply Subtype.ext; simp)
    (by intros; apply Subtype.ext; simp)
    (by intros; apply Subtype.ext; simp)
  exact T.mkContinuous₂ ‖L‖ (fun u v => L.le_opNorm₂ u v)

namespace Little

def constant : E →L[ℝ] Space β X E := by
  let c (v : E) := lift (β := β) (fun _ : X => v) continuous_const
    (by
      rw [show quotient β (fun _ : X => v) = fun _ => 0 by funext z; simp [quotient]]
      exact continuous_const)
  refine { toFun := c, map_add' := fun _ _ => sep _ _ fun _ => rfl,
           map_smul' := fun _ _ => sep _ _ fun _ => rfl, cont := ?_ }
  apply (Little.continuous_iff (u := c)).mpr
  refine ⟨continuous_fst,?_⟩
  change Continuous (fun p : E × X × X => quotient β (fun _ : X => p.1) p.2)
  simp only [quotient, sub_self, smul_zero]
  exact continuous_const

/-- Move the operator argument to the outside of a little Hölder field. -/
def applyField : Space β X (E →L[ℝ] F) →L[ℝ] E →L[ℝ] Space β X F :=
  let a : E →L[ℝ] (E →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F
  ((bilinear (X := X) (β := β) a).comp (constant (X := X) (β := β) (E := E))).flip

@[simp] theorem ev_applyField (v : Space β X (E →L[ℝ] F)) (u : E) (x : X) :
    ev x (applyField v u) = ev x v u := rfl

end Little
end Kahler
