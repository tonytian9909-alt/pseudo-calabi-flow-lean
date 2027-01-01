module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.CompactlySupported
import Mathlib.MeasureTheory.Measure.Regular
import Kahler.TestRestriction

/-! # Locally finite measures determined by smooth ambient tests

Use smooth cutoffs between compact and open subsets of the domain.
All integrations take place on the subtype. No bound on the total
mass or on the mass near the boundary is needed.
-/
@[expose] public section
namespace Kahler
open Set MeasureTheory TopologicalSpace Filter
open scoped ContDiff Distributions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Set E} {μ ν : Measure Ω}
  [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν]

/-- Even the smooth cutoffs taking values in the unit interval detect
the order on locally finite measures. -/
theorem local_measure_le_of_integral_le (op : IsOpen Ω)
    (h : ∀ b : E → ℝ, ContDiff ℝ ∞ b → HasCompactSupport b → tsupport b ⊆ Ω →
      (∀ x, b x ∈ Icc (0 : ℝ) 1) → (∫ x : Ω, b x ∂μ) ≤ ∫ x : Ω, b x ∂ν) : μ ≤ ν := by
  let : LocallyCompactSpace Ω := op.locallyCompactSpace
  refine Measure.le_iff'.mpr fun s => ?_
  rw [s.measure_eq_iInf_isOpen ν]
  refine le_iInf₂ fun U sub => le_iInf fun hu => (measure_mono sub).trans ?_
  rw [hu.measure_eq_iSup_isCompact μ]
  refine iSup₂_le fun K inc => iSup_le fun hk => ?_
  let V : Opens E := ⟨Subtype.val '' U, op.isOpenMap_subtypeVal _ hu⟩
  obtain ⟨b,bd,one⟩ := exists_test_cutoff (Ω := V) (hk.image continuous_subtypeVal)
    (image_mono inc)
  have supp : tsupport b ⊆ Ω := b.tsupport_subset.trans (by
    rintro _ ⟨x,_,rfl⟩
    exact x.property)
  let D : Opens E := ⟨Ω,op⟩
  let f : 𝓓(D, ℝ) := ⟨b,b.contDiff,b.hasCompactSupport,supp⟩
  have hi : Integrable (fun x : Ω => b x) μ := (testRestriction D f).integrable
  calc
    μ K ≤ ENNReal.ofReal (∫ x : Ω, b x ∂μ) :=
      hi.measure_le_integral (Eventually.of_forall fun x => (bd x).1)
        (fun x hx => (one (mem_image_of_mem Subtype.val hx)).ge)
    _ ≤ ENNReal.ofReal (∫ x : Ω, b x ∂ν) :=
      ENNReal.ofReal_le_ofReal (h b b.contDiff b.hasCompactSupport supp bd)
    _ ≤ ν U := by
      refine integral_le_measure (fun x _ => (bd x).2) ?_
      intro x hx
      exact (b.zero_on_compl (show x.val ∉ V from fun hV =>
        hx (Subtype.val_injective.mem_set_image.mp hV))).le

/-- Equality of all smooth compactly supported test integrals on an
open subset of a finite dimensional real normed space implies equality
of the two measures on that subset. -/
theorem local_measure_ext (op : IsOpen Ω)
    (h : ∀ b : E → ℝ, ContDiff ℝ ∞ b → HasCompactSupport b → tsupport b ⊆ Ω →
      (∫ x : Ω, b x ∂μ) = ∫ x : Ω, b x ∂ν) : μ = ν :=
  le_antisymm
    (local_measure_le_of_integral_le op fun b d c s _ => (h b d c s).le)
    (local_measure_le_of_integral_le op fun b d c s _ => (h b d c s).ge)

end Kahler
