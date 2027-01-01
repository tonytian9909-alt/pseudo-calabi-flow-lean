module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Topology.Instances.Matrix

/-! # A compact family stays in the positive cone

Compactness comes from a stronger norm. Passing to the closure preserves
semipositivity and a positive determinant lower bound pointwise, so no
joint choice of eigenvectors is needed.
-/
@[expose] public section
namespace Kahler
open Set Metric
open scoped ComplexOrder

variable {E V X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι] [DecidableEq ι]

theorem compact_positive (j : V →ₗ[ℝ] E) (compact : IsCompactOperator j)
    (g : X → E → Matrix ι ι ℂ) (cont : ∀ x, Continuous (g x))
    (d : X → ℝ) (hd : ∀ x, 0 < d x) (A : ℝ) :
    ∃ K : Set E, IsCompact K ∧ (∀ u ∈ K, ∀ x, (g x u).PosDef) ∧
      ∀ v, ‖v‖ ≤ A → (∀ x, (g x (j v)).PosDef) →
        (∀ x, d x ≤ (g x (j v)).det.re) → j v ∈ K := by
  obtain ⟨S,hs,sub⟩ := compact.image_closedBall_subset_compact A
  let Z := fun x => {u | (g x u).PosSemidef} ∩ {u | d x ≤ (g x u).det.re}
  have closed (x) : IsClosed (Z x) :=
    (isClosed_setOfPred_posSemidef.preimage (cont x)).inter
      (isClosed_le continuous_const (Complex.continuous_re.comp (cont x).matrix_det))
  refine ⟨S ∩ ⋂ x, Z x, hs.inter_right (isClosed_iInter closed), ?_, ?_⟩
  · intro u hu x
    obtain ⟨p,b⟩ := mem_iInter.mp hu.2 x
    exact (Matrix.PosSemidef.posDef_iff_det_ne_zero p).mpr (fun e => by
      have pos : 0 < (g x u).det.re := (hd x).trans_le b
      simp [e] at pos)
  · intro v hv hp hb
    exact ⟨sub ⟨v, by simpa [mem_closedBall] using hv, rfl⟩,
      mem_iInter.mpr fun x => ⟨(hp x).posSemidef,hb x⟩⟩

end Kahler
