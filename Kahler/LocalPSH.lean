module

public import Kahler.BoundedPSH
public import Kahler.Pluripotential.EnvelopeMaximal

/-! # Local competitors in the original domain

Only the values on the test set enter the submean and boundedness
conditions. Viewing the competitor as a function on the outer domain
keeps comparison and pasting in the same ambient space.
-/
@[expose] public section
namespace Kahler.InverseCapacity
open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

def localPSH (D : Set E) (O : Set D) (w : D → ℝ) : Prop :=
  boundedPSH (Subtype.val '' O) ((Subtype.val '' O).domRestrict (extension D w))

theorem localPSH_univ {D : Set E} {w : D → ℝ} :
    localPSH D univ w ↔ boundedPSH D w := by
  have eq : (Subtype.val '' (univ : Set D)) = D :=
    Set.ext fun y => ⟨by rintro ⟨z,_,rfl⟩; exact z.property,
      fun hy => ⟨⟨y,hy⟩,mem_univ _,rfl⟩⟩
  rw [localPSH,eq,domRestrict_extension]

end Kahler.InverseCapacity
