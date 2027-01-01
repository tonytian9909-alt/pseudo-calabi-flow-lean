module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Restriction of smooth tests to an open set

The ambient support of a test is compact and contained in the open set.
Restriction thus gives an injective linear map into compactly supported
continuous functions. In finite dimension a smooth cutoff on the support
of any continuous test gives the order bound needed for positive extension.
-/
@[expose] public section
noncomputable section
namespace Kahler
open Set TopologicalSpace
open scoped Distributions CompactlySupported

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Regard an ambient test supported inside Ω as a continuous test on Ω. -/
def testRestriction (Ω : Opens E) : 𝓓(Ω, ℝ) →ₗ[ℝ] C_c(↥Ω, ℝ) where
  toFun g :=
    { toFun := fun x => g x
      continuous_toFun := g.continuous.comp continuous_subtypeVal
      hasCompactSupport' := by
        have hk : IsCompact ((Subtype.val : Ω → E) ⁻¹' tsupport g) :=
          Topology.IsInducing.subtypeVal.isCompact_preimage' g.hasCompactSupport
            (fun x hx => ⟨⟨x, g.tsupport_subset hx⟩, rfl⟩)
        exact HasCompactSupport.intro hk fun _ hx => image_eq_zero_of_notMem_tsupport hx }
  map_add' _ _ := CompactlySupportedContinuousMap.ext fun _ => rfl
  map_smul' _ _ := CompactlySupportedContinuousMap.ext fun _ => rfl

@[simp] theorem testRestriction_apply {Ω : Opens E} (g : 𝓓(Ω, ℝ)) (x : Ω) :
    testRestriction Ω g x = g x := rfl

theorem testRestriction_injective (Ω : Opens E) : Function.Injective (testRestriction Ω) := by
  intro f g eq
  refine TestFunction.ext fun x => ?_
  by_cases hx : x ∈ Ω
  · exact DFunLike.congr_fun eq (⟨x, hx⟩ : Ω)
  · exact (f.zero_on_compl hx).trans (g.zero_on_compl hx).symm

variable [FiniteDimensional ℝ E]

/-- A nonnegative smooth test equal to one on a prescribed compact set. -/
theorem exists_test_cutoff {Ω : Opens E} {K : Set E} (hK : IsCompact K) (sub : K ⊆ Ω) :
    ∃ χ : 𝓓(Ω, ℝ), (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧ EqOn χ 1 K := by
  obtain ⟨V, op, inside, small, compact⟩ :=
    exists_open_between_and_isCompact_closure hK Ω.isOpen sub
  obtain ⟨χ, sm, range, supp, one⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) op hK.isClosed inside
  have support : tsupport χ = closure V := congrArg closure supp
  have hc : IsCompact (tsupport χ) := support.symm ▸ compact
  exact ⟨⟨χ, sm, hc, support.subset.trans small⟩,
    fun x => range (mem_range_self x), fun x hx => (one x).mp hx⟩

theorem testRestriction_cofinal (Ω : Opens E) :
    ∀ y : C_c(↥Ω, ℝ), ∃ p, 0 ≤ testRestriction Ω p + y := by
  intro y
  obtain ⟨C, bound⟩ := y.continuous.bounded_above_of_compact_support y.hasCompactSupport
  have compact := y.hasCompactSupport.isCompact.image continuous_subtypeVal
  obtain ⟨χ, range, one⟩ := exists_test_cutoff (Ω := Ω) compact
    (by rintro _ ⟨x, _, rfl⟩; exact x.property)
  refine ⟨C • χ, CompactlySupportedContinuousMap.le_def.mpr fun x => ?_⟩
  change 0 ≤ C * χ x + y x
  by_cases hx : x ∈ tsupport y
  · rw [one (mem_image_of_mem Subtype.val hx), Pi.one_apply, mul_one]
    exact neg_le_iff_add_nonneg.mp ((neg_le_abs _).trans (by simpa using bound x))
  · rw [image_eq_zero_of_notMem_tsupport hx, add_zero]
    exact mul_nonneg ((norm_nonneg _).trans (bound x)) (range x).1

end Kahler
