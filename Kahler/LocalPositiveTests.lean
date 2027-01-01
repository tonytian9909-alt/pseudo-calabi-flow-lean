module

public import Kahler.LocalVariationDensity
public import Kahler.TestLpDensity
public import Kahler.L2PositiveCone

/-! # Local positive tests of unit mass determine the L² order

A neighborhood may vary with its center. The finite decomposition of
each test preserves positivity, so a piece with zero integral already
vanishes in L², even for measures without full support.
-/
@[expose] public section
namespace Kahler.ComplexCover
open MeasureTheory
open scoped Topology RealInnerProductSpace

variable {ι κ M : Type*} [Fintype ι] [MetricSpace M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] (a : ComplexCover ι κ M)
  (μ : Measure M) [IsFiniteMeasure μ] {U : M → Set M}

/-- A positive local test can be rescaled without enlarging its support.
No normalization is performed in the zero-mass case. -/
private theorem nonneg_pairing_of_unit_mass (y : Lp ℝ 2 μ)
    (check : ∀ φ : a.Test4, (∀ z, 0 ≤ φ.val z) → (∫ z, φ.val z ∂μ) = 1 →
      (∃ x, tsupport φ.val ⊆ U x) → 0 ≤ ⟪a.test4ToLp μ 2 φ,y⟫)
    (g : a.Test4) (pos : ∀ z, 0 ≤ g.val z) (loc : ∃ x, tsupport g.val ⊆ U x) :
    0 ≤ ⟪a.test4ToLp μ 2 g,y⟫ := by
  let m := ∫ z, g.val z ∂μ
  rcases (show 0 ≤ m from integral_nonneg pos).eq_or_lt with zero|hm
  · have int := (a.continuous_test4 g).integrable_of_hasCompactSupport (μ := μ)
      (HasCompactSupport.of_compactSpace _)
    have ae := (integral_eq_zero_iff_of_nonneg pos int).mp zero.symm
    have eq : a.test4ToLp μ 2 g = 0 :=
      Lp.eq_zero_iff_ae_eq_zero.mpr ((a.coeFn_test4ToLp μ 2 g).trans ae)
    rw [eq,inner_zero_left]
  obtain ⟨x,hx⟩ := loc
  have mass : (∫ z, (m⁻¹ • g).val z ∂μ) = 1 := by
    change (∫ z, m⁻¹ * g.val z ∂μ) = 1
    rw [integral_const_mul]
    exact inv_mul_cancel₀ hm.ne'
  have res := check (m⁻¹ • g) (fun z => mul_nonneg (inv_pos.mpr hm).le (pos z))
    mass ⟨x,(tsupport_smul_subset_right (fun _ => m⁻¹) g.val).trans hx⟩
  rw [map_smul,real_inner_smul_left] at res
  exact nonneg_of_mul_nonneg_right res (inv_pos.mpr hm)

/-- Fourth-order tests of unit mass supported in individual members of
the prescribed neighborhood cover detect the positive cone. -/
theorem l2_nonneg_of_local_test4 (hU : ∀ x, U x ∈ 𝓝 x) (y : Lp ℝ 2 μ)
    (check : ∀ φ : a.Test4, (∀ z, 0 ≤ φ.val z) → (∫ z, φ.val z ∂μ) = 1 →
      (∃ x, tsupport φ.val ⊆ U x) → 0 ≤ ⟪a.test4ToLp μ 2 φ,y⟫) :
    0 ≤ y := by
  apply (l2_nonneg_iff_inner_nonneg y).mpr
  intro v hv
  refine a.induction_nonneg_test4ToLp μ (by simp) (P := fun z => 0 ≤ ⟪z,y⟫)
    (isClosed_le continuous_const (continuous_id.inner continuous_const)) ?_ hv
  intro g pos
  obtain ⟨s,f,sum,loc⟩ := localize_test4_subordinate hU (a := a)
    (g := a.test4ToContinuousMap g) g.property
  change 0 ≤ ⟪ContinuousMap.toLp 2 μ ℝ (a.test4ToContinuousMap g),y⟫
  rw [← sum,map_sum,sum_inner]
  refine Finset.sum_nonneg fun j _ => ?_
  obtain ⟨reg,supp,nn⟩ := loc j
  exact a.nonneg_pairing_of_unit_mass μ y check ⟨f j,reg⟩
    (fun z => nn z (pos z)) ⟨j.val,supp⟩

end Kahler.ComplexCover
