module

public import Kahler.WeakSecond
public import Kahler.WeakDifferentialUnique

/-! # Uniqueness of a weak second derivative

Only finitely many fixed covector evaluations are needed, so the null
set is common to the full bilinear form, including both ordered slots.
-/
@[expose] public section
namespace Kahler
open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [IsLocallyFiniteMeasure ν]
  {U : Set E} {G : E → E →L[ℝ] ℝ} {B B' : E → E →L[ℝ] E →L[ℝ] ℝ}

theorem HasWeakSecondOn.ae_eq (h : HasWeakSecondOn ν U G B) (op : IsOpen U)
    (h' : HasWeakSecondOn ν U G B')
    (m : MemLp B 2 (ν.restrict U)) (m' : MemLp B' 2 (ν.restrict U)) :
    B =ᵐ[ν.restrict U] B' := by
  let e := Module.finBasis ℝ E
  have eq (i) : ∀ᵐ y ∂ν.restrict U, (B y).flip (e i) = (B' y).flip (e i) := by
    let : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
    let : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
    let L : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
      ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) ℝ (ContinuousLinearMap.apply ℝ ℝ (e i))
    exact (h (e i)).ae_eq op (h' (e i)) (L.comp_memLp' m) (L.comp_memLp' m')
  filter_upwards [ae_all_iff.mpr eq] with y hy
  apply (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).injective
  exact ContinuousLinearMap.coe_injective (e.ext hy)

end Kahler
