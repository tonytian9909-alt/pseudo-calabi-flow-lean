module

public import Kahler.HolderSpaces.LittleExtension
public import Kahler.HolderSpaces.LittleRealization

/-! # Extension of operator fields tested on a fixed vector -/
@[expose] public section
noncomputable section
namespace Kahler.Little.Realization
open ContinuousLinearMap

variable {X W F P : Type*} [MetricSpace X] [CompactSpace X] [MetricSpace W]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup P] [NormedSpace ℝ P]
  {D K : Set W} [CompactSpace ↥D] {e : OpenPartialHomeomorph W X}
  (r : Realization X F) (lip : ChartBiLip e) (hk : IsCompact K)
  (sub : K ⊆ interior D) (src : D ⊆ e.source)

include lip hk sub src in
theorem operatorExtension :
    ∃ A : supported r.β D K (P →L[ℝ] ℝ) →L[ℝ] P →L[ℝ] F,
      (∀ u, ∀ z : D, (r.ev (e z)).comp (A u) = supportedEval z u) ∧
      (∀ u x, x ∉ e '' K → (r.ev x).comp (A u) = 0) := by
  let T := extend (B := P →L[ℝ] ℝ) r.pos lip hk sub src
  let A := (compL ℝ P (Space r.β X ℝ) F r.equiv.symm.toContinuousLinearMap).comp
    ((applyField (β := r.β) (X := X) (E := P) (F := ℝ)).comp T)
  have val (u : supported r.β D K (P →L[ℝ] ℝ)) (x : X) :
      (r.ev x).comp (A u) = Little.ev x (T u) :=
    ContinuousLinearMap.ext fun p => r.ev_symm x (applyField (T u) p)
  refine ⟨A, fun u z => (val u (e z)).trans ?_, fun u x hx => (val u x).trans ?_⟩
  · exact ev_extend r.pos lip hk sub src u z
  · exact ev_extend_of_notMem r.pos lip hk sub src u hx

end Kahler.Little.Realization

