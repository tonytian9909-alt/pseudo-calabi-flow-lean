module

public import Kahler.FormPotential
public import Kahler.RechartGeometry

/-! # Hermitian forms on a reindexed cover

The retained charts cover the space and use their original coordinates.
The pointwise choice of a preferred chart may change. Agreement of coefficient
fields descends along the transition law.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Rechart

variable {ι κ M J : Type*} [Fintype ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} (r : a.Rechart J)
  (fixed : ∀ j, r.change j = Homeomorph.refl (ι → ℂ))

include fixed in
theorem reindex_chart (i : J) : r.atlas.e i = a.e (r.old i) := by
  change (r.change i).transOpenPartialHomeomorph (a.e (r.old i)) = _
  rw [fixed i]
  rfl

variable [DecidableEq ι]

def reindexForm (T : a.Form) : r.atlas.Form where
  coeff i := T.coeff (r.old i)
  cont i := by rw [r.reindex_chart fixed]; exact T.cont _
  herm i y hy := by rw [r.reindex_chart fixed] at hy; exact T.herm _ _ hy
  change {i j y} hi hj := by
    rw [r.reindex_chart fixed] at hi
    rw [r.reindex_chart fixed,r.reindex_chart fixed] at hj
    rw [ComplexCover.tr,r.reindex_chart fixed,r.reindex_chart fixed]
    exact T.change hi hj

@[simp] theorem reindexForm_coeff (T : a.Form) (i : J) (y : ι → ℂ) :
    (r.reindexForm fixed T).coeff i y = T.coeff (r.old i) y := rfl

/-- The retained indices need not include every original index. -/
theorem coeff_of_reindex {S T : a.Form}
    (eq : ∀ i y, y ∈ (r.atlas.e i).source →
      (r.reindexForm fixed S).coeff i y = (r.reindexForm fixed T).coeff i y)
    (i : κ) (y : ι → ℂ) (hy : y ∈ (a.e i).source) : S.coeff i y = T.coeff i y := by
  obtain ⟨j,hj⟩ := r.covers (a.e i y)
  have mem : a.tr i (r.old j) y ∈ (r.atlas.e j).source := by
    rw [r.reindex_chart fixed]
    exact a.tr_mem hj
  have e : S.coeff (r.old j) (a.tr i (r.old j) y) =
      T.coeff (r.old j) (a.tr i (r.old j) y) := eq j _ mem
  rw [S.change hy hj,T.change hy hj,e]

theorem hessian_of_reindex (T : a.Form) {v : M → ℝ} (hv : a.Twice v)
    (eq : ∀ i y, y ∈ (r.atlas.e i).source →
      r.atlas.hessian v i y = (r.reindexForm fixed T).coeff i y) :
    ∀ i y, y ∈ (a.e i).source → a.hessian v i y = T.coeff i y := by
  apply r.coeff_of_reindex fixed (S := Form.hess v hv) (T := T)
  intro i y hy
  have e := eq i y hy
  rw [ComplexCover.hessian,r.reindex_chart fixed] at e
  exact e

end Kahler.ComplexCover.Rechart
