module

public import Kahler.HolderSpaces.LittleOperator

/-! # Fields vanishing outside a fixed set and their pointwise operations -/
@[expose] public section
noncomputable section
namespace Kahler.Little
open Set

variable {W : Type*} [MetricSpace W]

def supported (β : ℝ) (D K : Set W) (B : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B] :
    Submodule ℝ (Space β ↥D B) where
  carrier := {u | ∀ z : D, z.val ∉ K → ev z u = 0}
  zero_mem' := fun _ _ => map_zero _
  add_mem' := by
    intro u v hu hv z hz
    rw [map_add, hu z hz, hv z hz, zero_add]
  smul_mem' := by
    intro c u hu z hz
    rw [map_smul, hu z hz, smul_zero]

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] {β : ℝ}
  {K D : Set W}

theorem isClosed_supported : IsClosed (supported β D K B : Set (Space β ↥D B)) := by
  change IsClosed {u : Space β ↥D B | ∀ z : D, z.val ∉ K → ev z u = 0}
  rw [ofPred_forall]
  refine isClosed_iInter fun z => ?_
  rw [ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_eq (ev z).continuous continuous_const

instance [CompactSpace ↥D] [CompleteSpace B] : CompleteSpace ↥(supported β D K B) :=
  isClosed_supported.completeSpace_coe

variable [CompactSpace ↥D] {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def supportedEval (z : D) : supported β D K B →L[ℝ] B :=
  (ev z).comp (supported β D K B).subtypeL

omit [CompactSpace ↥D] in
theorem supportedSep (u v : supported β D K B)
    (h : ∀ z, supportedEval z u = supportedEval z v) : u = v :=
  Subtype.ext (sep _ _ h)

instance : NormedAddCommGroup ↥(supported β D K B) := (supported β D K B).normedAddCommGroup
instance : NormedSpace ℝ ↥(supported β D K B) := (supported β D K B).normedSpace

def supportedApply :
    supported β D K (E →L[ℝ] B) →L[ℝ] E →L[ℝ] supported β D K B := by
  refine restrictBilinear (E := Space β ↥D (E →L[ℝ] B)) (F := E) (G := Space β ↥D B)
    applyField (supported β D K _) (supported β D K _) ?_
  intro u v z hz
  rw [ev_applyField, u.property z hz]
  rfl

def supportedPair (L : E →L[ℝ] F →L[ℝ] B) :
    supported β D K E →L[ℝ] Space β ↥D F →L[ℝ] supported β D K B := by
  refine restrictBilinear (E := Space β ↥D E) (F := Space β ↥D F) (G := Space β ↥D B)
    (bilinear L) (supported β D K _) (supported β D K _) ?_
  intro u v z hz
  rw [ev_bilinear, u.property z hz, map_zero]
  rfl

end Kahler.Little
