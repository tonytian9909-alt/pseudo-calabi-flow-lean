module

public import LCMA.WeakEquation
public import LCMA.L2Order
public import Kahler.L2PositiveCone
import Mathlib.Tactic.Ring

/-! # Positive shifted inverses for distributional data

Tian–Zheng (4.27). To compare two L² solutions it suffices to compare
their sources on nonnegative C² tests. Existence for arbitrary data
is asserted only on the continuous energy dual. No pointwise value
of a dual functional or a weak solution is used.
-/
@[expose] public section
namespace LCMA
open Kahler Kahler.ComplexCover MeasureTheory
open scoped RealInnerProductSpace

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover ι κ X} {b : a.Potential} {g : b.SameClass} {t : ℝ}
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
  {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  (p : SlicePoisson g E Y) (ht : 0 < t)

local notation "H" => Lp ℝ 2 (b.probability ν)
local notation "core" => b.dirichletCore w ν g
local notation "V" => EnergyCore.Space (core)
local notation "j" => EnergyCore.inclusion (core)
local notation "T" => EnergyCore.ofTest (core)
local notation "R" => l2Resolvent w ν p ht

include w p ht in
/-- Weak maximum principle for the transpose of I − tL. Solve on positive
classical data, then use the density of the positive test cone. -/
theorem shiftedL2_nonneg_of_positive_image {u : H}
    (h : ∀ ξ : a.Test, (∀ x, 0 ≤ ξ.val x) → 0 ≤ b.shiftedL2 g.val ν t ξ →
      0 ≤ ⟪b.shiftedL2 g.val ν t ξ,u⟫) :
    0 ≤ u := by
  apply (l2_nonneg_iff_inner_nonneg u).mpr
  intro f hf
  refine a.induction_nonneg_test4ToLp (b.probability ν) (by simp)
    (P := fun y => 0 ≤ ⟪y,u⟫)
    (isClosed_le continuous_const (continuous_id.inner continuous_const)) ?_ hf
  intro φ pos
  obtain ⟨ψ,⟨reg,eq⟩,_⟩ := Approx.exists_unique w ν p ht
    (u := φ.val) (fun i => (φ.property i).of_le (by norm_num))
  let ξ : a.Test := ⟨ψ,reg⟩
  have im : b.shiftedL2 g.val ν t ξ = a.test4ToLp (b.probability ν) 2 φ :=
    b.shiftedL2_eq g.val ν t ξ (a.test4ToContinuousMap φ) eq
  have le := l2Resolvent_nonneg w ν p ht (a.test4ToLp_nonneg (b.probability ν) 2 pos)
  rw [← im,l2Resolvent_shift] at le
  have ae : ∀ᵐ x ∂b.probability ν, 0 ≤ ξ.val x := by
    filter_upwards [(Lp.coeFn_nonneg _).mpr le,b.testL2_ae ν ξ] with x hx he
    exact hx.trans_eq he
  rw [← im]
  refine h ξ (fun x => (isClosed_le continuous_const (a.continuous_val ξ)).closure_subset
    (Measure.dense_of_ae ae x)) ?_
  rw [im]
  exact a.test4ToLp_nonneg (b.probability ν) 2 pos

include w p ht in
theorem shiftedL2_nonneg_of_tests {u : H}
    (h : ∀ ξ : a.Test, (∀ x, 0 ≤ ξ.val x) → 0 ≤ ⟪b.shiftedL2 g.val ν t ξ,u⟫) :
    0 ≤ u :=
  shiftedL2_nonneg_of_positive_image w ν p ht (fun ξ pos _ => h ξ pos)

include w p ht in
theorem shiftedDual_le {u v : H}
    (h : ∀ ξ : a.Test, (∀ x, 0 ≤ ξ.val x) →
      t⁻¹ * testPairing b ν u ξ - distributionL ν g u ξ ≤
      t⁻¹ * testPairing b ν v ξ - distributionL ν g v ξ) : u ≤ v := by
  apply sub_nonneg.mp
  apply shiftedL2_nonneg_of_tests w ν p ht
  intro ξ pos
  have bound := mul_le_mul_of_nonneg_left (h ξ pos) ht.le
  rw [mul_sub,mul_inv_cancel_left₀ ht.ne',mul_sub,mul_inv_cancel_left₀ ht.ne'] at bound
  rw [inner_sub_right,b.shiftedL2_apply,inner_sub_left,inner_sub_left,
    real_inner_smul_left,real_inner_smul_left]
  exact sub_nonneg.mpr bound

include w p ht in
/-- A distributional comparison with L¹ right hand sides. Existence
of the L² solutions is a separate condition. -/
theorem shiftedDual_le_of_integral {u v : H} {f h : X → ℝ}
    (hf : Integrable f (b.probability ν)) (hh : Integrable h (b.probability ν))
    (le : f ≤ᵐ[b.probability ν] h)
    (sub : ∀ ξ : a.Test, (∀ x, 0 ≤ ξ.val x) →
      t⁻¹ * testPairing b ν u ξ - distributionL ν g u ξ ≤
        ∫ x, ξ.val x * f x ∂b.probability ν)
    (sup : ∀ ξ : a.Test, (∀ x, 0 ≤ ξ.val x) →
      (∫ x, ξ.val x * h x ∂b.probability ν) ≤
        t⁻¹ * testPairing b ν v ξ - distributionL ν g v ξ) : u ≤ v := by
  apply shiftedDual_le w ν p ht
  intro ξ pos
  have ct := a.continuous_val ξ
  obtain ⟨C,cap⟩ := (HasCompactSupport.of_compactSpace ξ.val).exists_bound_of_continuous ct
  have bd := ae_of_all (b.probability ν) cap
  exact (sub ξ pos).trans ((integral_mono_ae
    (hf.bdd_mul ct.aestronglyMeasurable bd) (hh.bdd_mul ct.aestronglyMeasurable bd)
    (le.mono fun x hx => mul_le_mul_of_nonneg_left hx (pos x))).trans (sup ξ pos))

include p ht in
/-- Order on the continuous dual is tested only on classical functions.
The conclusion compares the L² representatives almost everywhere. -/
theorem shiftedEnergy_le_of_tests {u v : V}
    (h : ∀ ξ : a.Test, (∀ x, 0 ≤ ξ.val x) →
      shiftedEnergy j t⁻¹ u (T ξ) ≤ shiftedEnergy j t⁻¹ v (T ξ)) :
    j u ≤ j v := by
  apply shiftedDual_le w ν p ht
  intro ξ pos
  have le := h ξ pos
  rw [b.shiftedEnergy_test,b.shiftedEnergy_test] at le
  exact le

include p ht in
theorem shiftedEnergy_order {F G : V →L[ℝ] ℝ} {u v : V}
    (left : ∀ ξ, shiftedEnergy j t⁻¹ u ξ = F ξ)
    (right : ∀ ξ, shiftedEnergy j t⁻¹ v ξ = G ξ)
    (le : ∀ ξ : a.Test, (∀ x, 0 ≤ ξ.val x) → F (T ξ) ≤ G (T ξ)) :
    j u ≤ j v :=
  shiftedEnergy_le_of_tests w ν p ht fun ξ pos => by rw [left,right]; exact le ξ pos

/-- On L² data the inverse of t⁻¹ − L is precisely t Rₜ. -/
theorem shiftedEnergy_l2_iff (f : H) (u : V) :
    (∀ ξ : V, shiftedEnergy j t⁻¹ u ξ = ⟪f,j ξ⟫) ↔ j u = t • R f := by
  obtain ⟨v,⟨hv,eq⟩,_⟩ := variationalResolvent w ν p ht (t • f)
  rw [map_smul] at eq
  have solve (ξ : V) : shiftedEnergy j t⁻¹ v ξ = ⟪f,j ξ⟫ := by
    rw [hv,real_inner_smul_left,inv_mul_cancel_left₀ ht.ne']
  constructor
  · intro hu
    have uniq := existsUnique_shiftedEnergy j (core).inclusion_norm (inv_pos.mpr ht)
      ((innerSL ℝ f).comp j)
    rw [uniq.unique (y₁ := u) (y₂ := v) hu solve, eq]
  · intro e
    rw [(core).inclusion_injective (e.trans eq.symm)]
    exact solve

end LCMA
