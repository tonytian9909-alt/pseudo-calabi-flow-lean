module

public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Analysis.Convex.Cone.Extension

/-! # Representing positive functionals on a space of tests

The test space need not carry an order or topology. Its linear embedding
determines positivity, and cofinality supplies the majorants needed for
the M. Riesz extension theorem. No uniqueness of the extension is asserted.
-/

@[expose] public section
namespace Kahler

open MeasureTheory
open scoped CompactlySupported

variable {P : Type*} [AddCommGroup P] [Module ℝ P]

/-- Extend along a linear embedding with order-cofinal range. -/
theorem exists_positive_extension {E : Type*} [AddCommGroup E] [Module ℝ E]
    [PartialOrder E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E]
    (T : P →ₗ[ℝ] E) (inj : Function.Injective T)
    (cofinal : ∀ y : E, ∃ p, 0 ≤ T p + y)
    (L : P →ₗ[ℝ] ℝ) (pos : ∀ p, 0 ≤ T p → 0 ≤ L p) :
    ∃ Λ : E →ₚ[ℝ] ℝ, ∀ p, Λ (T p) = L p := by
  let e := LinearEquiv.ofInjective T inj
  let f : E →ₗ.[ℝ] ℝ := ⟨T.range, L.comp e.symm.toLinearMap⟩
  have nonneg (x : f.domain) (hx : 0 ≤ (x : E)) : 0 ≤ f x := by
    apply pos (e.symm x)
    rwa [LinearEquiv.ofInjective_symm_apply]
  have majorant (y : E) : ∃ x : f.domain, 0 ≤ (x : E) + y := by
    obtain ⟨p, hp⟩ := cofinal y
    exact ⟨e p, hp⟩
  obtain ⟨g, agree, hg⟩ := riesz_extension (PointedCone.positive ℝ E) f nonneg majorant
  refine ⟨PositiveLinearMap.mk₀ g hg, fun p => ?_⟩
  exact (agree (e p)).trans (congrArg L (e.symm_apply_apply p))

/-- A positive functional on a cofinal space of compactly supported tests
is represented by a locally finite regular Borel measure. -/
theorem exists_measure_of_positive_extension {X : Type*} [TopologicalSpace X]
    [T2Space X] [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (T : P →ₗ[ℝ] C_c(X, ℝ)) (inj : Function.Injective T)
    (cofinal : ∀ y : C_c(X, ℝ), ∃ p, 0 ≤ T p + y)
    (L : P →ₗ[ℝ] ℝ) (pos : ∀ p, 0 ≤ T p → 0 ≤ L p) :
    ∃ μ : Measure X, μ.Regular ∧ IsLocallyFiniteMeasure μ ∧
      ∀ p, (∫ x, T p x ∂μ) = L p := by
  have : PosSMulMono ℝ C_c(X, ℝ) :=
    ⟨fun _ ha _ _ h x => smul_le_smul_of_nonneg_left (h x) ha⟩
  obtain ⟨Λ, agree⟩ := exists_positive_extension T inj cofinal L pos
  refine ⟨RealRMK.rieszMeasure Λ, inferInstance, inferInstance, fun p => ?_⟩
  exact (RealRMK.integral_rieszMeasure Λ (T p)).trans (agree p)

end Kahler
