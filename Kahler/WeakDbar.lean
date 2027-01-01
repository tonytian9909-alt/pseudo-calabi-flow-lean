module

public import Kahler.WeakHolomorphic

/-! # Distributional ∂̄ in complex coordinates

Use the same bilinear test pairing as `WeakHolomorphic`. Differentiation
preserves the class of tests, so the commutation of their second
derivatives gives closedness without any regularity of the coefficients.
-/
@[expose] public section
namespace Kahler
open MeasureTheory ComplexCoordinates ComplexHessian
open scoped ContDiff

/-- A continuous compactly supported test localizes an L¹loc function. -/
theorem integrableOn_mul_test {E : Type*} [TopologicalSpace E] [T2Space E]
    [MeasurableSpace E] [BorelSpace E] {ν : Measure E} {U : Set E} {f ψ : E → ℂ}
    (hf : LocallyIntegrableOn f U ν) (cont : Continuous ψ) (compact : HasCompactSupport ψ)
    (sub : tsupport ψ ⊆ U) : IntegrableOn (fun y => f y * ψ y) U ν := by
  have h := (hf.integrableOn_compact_subset sub compact).mul_continuousOn
    cont.continuousOn compact
  exact ((integrableOn_iff_integrable_of_support_subset
    ((Function.support_mul_subset_right f ψ).trans (subset_tsupport ψ))).mp h).integrableOn

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Weak derivative with locally integrable coefficients in the d z̄ basis. -/
def HasWeakDbar (ν : Measure (ι → ℂ)) (U : Set (ι → ℂ)) (F : (ι → ℂ) → ℂ)
    (G : (ι → ℂ) → ι → ℂ) : Prop :=
  LocallyIntegrableOn F U ν ∧ (∀ j, LocallyIntegrableOn (fun y => G y j) U ν) ∧
  ∀ j : ι, ∀ ψ : (ι → ℂ) → ℂ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
    (∫ y in U, G y j * ψ y ∂ν) = -(∫ y in U, F y * dbar (X j) (Y j) ψ y ∂ν)

/-- Distributional closedness of a (0,1)-form. -/
def DbarClosed (ν : Measure (ι → ℂ)) (U : Set (ι → ℂ)) (G : (ι → ℂ) → ι → ℂ) : Prop :=
  ∀ j k : ι, ∀ ψ : (ι → ℂ) → ℂ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
    (∫ y in U, G y j * dbar (X k) (Y k) ψ y ∂ν) =
      ∫ y in U, G y k * dbar (X j) (Y j) ψ y ∂ν

variable {ν : Measure (ι → ℂ)} {U : Set (ι → ℂ)} {F u : (ι → ℂ) → ℂ} {G : (ι → ℂ) → ι → ℂ}

private theorem dbar_test {ψ : (ι → ℂ) → ℂ} (smooth : ContDiff ℝ ∞ ψ)
    (compact : HasCompactSupport ψ) (sub : tsupport ψ ⊆ U) (j : ι) :
    ContDiff ℝ ∞ (dbar (X j) (Y j) ψ) ∧ HasCompactSupport (dbar (X j) (Y j) ψ) ∧
      tsupport (dbar (X j) (Y j) ψ) ⊆ U := by
  have supp : tsupport (dbar (X j) (Y j) ψ) ⊆ tsupport ψ := by
    refine closure_minimal ?_ (isClosed_tsupport _)
    intro y hy
    by_contra off
    exact hy (by simp [dbar, fderiv_of_notMem_tsupport ℝ off])
  exact ⟨contDiff_iff_contDiffAt.mpr fun _ => contDiff_dbar _ _ smooth.contDiffAt (by simp),
    compact.of_isClosed_subset (isClosed_tsupport _) supp, supp.trans sub⟩

/-- A weak ∂̄ is automatically ∂̄-closed. -/
theorem HasWeakDbar.closed (h : HasWeakDbar ν U F G) : DbarClosed ν U G := by
  intro j k ψ smooth compact sub
  obtain ⟨dj, cj, sj⟩ := dbar_test smooth compact sub j
  obtain ⟨dk, ck, sk⟩ := dbar_test smooth compact sub k
  have eq : dbar (X j) (Y j) (dbar (X k) (Y k) ψ) =
      dbar (X k) (Y k) (dbar (X j) (Y j) ψ) :=
    funext fun _ => dbar_dbar _ _ _ _ (smooth.contDiffAt.of_le (by simp))
  rw [h.2.2 j _ dk ck sk, h.2.2 k _ dj cj sj, eq]

/-- Solutions with identical weak ∂̄ differ by a weakly holomorphic function. -/
theorem HasWeakDbar.sub (h : HasWeakDbar ν U F G) (h' : HasWeakDbar ν U u G) :
    WeakHolomorphic ν U (F - u) := by
  refine ⟨h.1.sub h'.1, ?_⟩
  intro j ψ smooth compact sub
  obtain ⟨d, c, s⟩ := dbar_test smooth compact sub j
  simp only [Pi.sub_apply, sub_mul]
  rw [integral_sub (integrableOn_mul_test h.1 d.continuous c s)
    (integrableOn_mul_test h'.1 d.continuous c s), sub_eq_zero]
  exact neg_injective ((h.2.2 j ψ smooth compact sub).symm.trans (h'.2.2 j ψ smooth compact sub))

end Kahler
