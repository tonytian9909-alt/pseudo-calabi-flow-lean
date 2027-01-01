module

public import Kahler.WeakDifferential
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! # Almost-everywhere uniqueness of a weak differential

Test each coordinate of the covector separately. A finite basis allows
one exceptional null set for the full differential. The domain need not
have finite measure.
-/

@[expose] public section
namespace Kahler
open MeasureTheory Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ν : Measure E} {U : Set E} {f : E → ℝ}

/-- The weak component is determined by the smooth tests supported in U.
Using the restricted measure keeps both integrals in the defining identity. -/
theorem HasWeakDirectionalOn.ae_eq {v : E} {g g' : E → ℝ}
    (h : HasWeakDirectionalOn ν U f g v) (op : IsOpen U)
    (h' : HasWeakDirectionalOn ν U f g' v)
    (m : LocallyIntegrable g (ν.restrict U)) (m' : LocallyIntegrable g' (ν.restrict U)) :
    g =ᵐ[ν.restrict U] g' := by
  have eq : ∀ᵐ y ∂ν.restrict U, y ∈ U → (g - g') y = 0 := by
    apply op.ae_eq_zero_of_integral_contDiff_smul_eq_zero ((m.sub m').locallyIntegrableOn U)
    intro ψ smooth compact sub
    simp only [Pi.sub_apply, smul_sub]
    rw [integral_sub (m.integrable_smul_left_of_hasCompactSupport smooth.continuous compact)
      (m'.integrable_smul_left_of_hasCompactSupport smooth.continuous compact), sub_eq_zero]
    simpa only [smul_eq_mul, mul_comm] using
      (h ψ smooth compact sub).trans (h' ψ smooth compact sub).symm
  filter_upwards [eq, ae_restrict_mem op.measurableSet] with y hy mem
  exact sub_eq_zero.mp (hy mem)

theorem HasWeakDifferentialOn.ae_eq [IsLocallyFiniteMeasure ν]
    {G G' : E → E →L[ℝ] ℝ} (h : HasWeakDifferentialOn ν U f G) (op : IsOpen U)
    (h' : HasWeakDifferentialOn ν U f G')
    (m : MemLp G 2 (ν.restrict U)) (m' : MemLp G' 2 (ν.restrict U)) :
    G =ᵐ[ν.restrict U] G' := by
  let e := Module.finBasis ℝ E
  have eq (i) : ∀ᵐ y ∂ν.restrict U, G y (e i) = G' y (e i) := by
    let L := ContinuousLinearMap.apply ℝ ℝ (e i)
    exact (h (e i)).ae_eq op (h' (e i))
      ((L.comp_memLp' m).locallyIntegrable one_le_two)
      ((L.comp_memLp' m').locallyIntegrable one_le_two)
  filter_upwards [ae_all_iff.mpr eq] with y hy
  exact ContinuousLinearMap.coe_injective (e.ext hy)

end Kahler
