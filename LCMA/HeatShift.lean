module

public import Kahler.Heat.HeatShiftL2
public import LCMA.L2Resolvent

/-! # Testing (5.43b) on the actual weak shifted equation -/
@[expose] public section
namespace LCMA
open Kahler Kahler.ComplexCover MeasureTheory Set
open scoped RealInnerProductSpace ENNReal

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover ι κ X} {b : a.Potential} {g : b.SameClass}
  {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure] {t r ε M D I : ℝ}

local notation "μ" => b.probability ν
local notation "H" => Lp ℝ 2 μ

/-- Test the adjoint heat equation only on positive initial values.
Heat at the terminal time may have a metric-dependent smoothing factor. -/
theorem WeakApprox.heat_split {h v : H} (sol : WeakApprox ν g t h v)
    (ht : 0 < t) (ht₁ : t ≤ 1) (he : 0 < ε) (le : ε ≤ r)
    (hn : 0 ≤ h) (hm : 0 ≤ M) (size : ∀ᵐ x ∂μ, |h x| ≤ M) (hi : 0 ≤ I)
    (paths : ∀ φ : a.Test4, (∀ x, 0 ≤ φ.val x) → ∃ u : ℝ → H,
      HeatTest (b.testL2 ν) (b.lcmaL2 g.val ν) (a.test4ToLp μ 2 φ) r u ∧
      ‖u r‖ ≤ D * (∫ y, φ.val y ∂μ) ∧
      (∫ s in ε..r, ⟪u s,h⟫) ≤ I * (∫ y, φ.val y ∂μ)) :
    ∃ Z : ℝ, 0 ≤ Z ∧ eLpNorm (⇑(t • v)) ∞ μ = ENNReal.ofReal Z ∧
      (1 - Real.exp (-r)) * Z ≤ ε * M + I := by
  let P (k : H) := ∃ φ : a.Test4, (∀ x, 0 ≤ φ.val x) ∧ k = a.test4ToLp μ 2 φ
  have unit : ∀ᵐ x ∂μ, ContinuousMap.toLp 2 μ ℝ (ContinuousMap.const X (1:ℝ)) x = 1 :=
    ContinuousMap.coeFn_toLp μ (ContinuousMap.const X (1:ℝ))
  refine heat_shift_split (P := P) (D := D) (J := b.testL2 ν) (L := b.lcmaL2 g.val ν)
    ?_ unit ?_ ht ht₁ he le hn hm size hi sol ?_
  · intro y test
    apply (l2_nonneg_iff_inner_nonneg y).mpr
    intro k hk
    exact a.induction_nonneg_test4ToLp μ (by simp) (P := fun x => 0 ≤ ⟪x,y⟫)
      (isClosed_le continuous_const (continuous_id.inner continuous_const))
      (fun φ nn => test _ ⟨φ,nn,rfl⟩) hk
  · rintro k ⟨φ,nn,rfl⟩
    exact a.test4ToLp_nonneg μ 2 nn
  · rintro k ⟨φ,nn,rfl⟩
    rw [integral_congr_ae (a.coeFn_test4ToLp μ 2 φ)]
    exact paths φ nn

end LCMA
