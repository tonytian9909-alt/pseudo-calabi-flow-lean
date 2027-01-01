module

public import LCMA.ShiftedCover
public import Kahler.ShiftedL2
public import Kahler.SymmetricResolvent
public import Kahler.TestLpDensity

/-! # The LCMA resolvent on the full background L² space

Tian–Zheng, Definition 1.3. The weak identity here uses C² tests with
the two derivatives on the test function. The range of I − tL on these
tests contains every C⁴ test by the classical projected Poisson solve.
Thus uniqueness holds for all L² inputs, including the constant mode.
-/
@[expose] public section
noncomputable section
namespace LCMA
open Kahler Kahler.ComplexCover MeasureTheory
open scoped ENNReal RealInnerProductSpace

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover ι κ X} {b : a.Potential} {g : b.SameClass} {t : ℝ}
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

local notation "H" => Lp ℝ 2 (b.probability ν)

/-- Transposition against classical tests, with the background probability
measure on both sides and L = ρ Δ in the shifted operator. -/
def WeakApprox (g : b.SameClass) (t : ℝ) (u v : H) : Prop :=
  ∀ ξ : a.Test, ⟪b.shiftedL2 g.val ν t ξ, v⟫ = ⟪b.testL2 ν ξ, u⟫

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  (p : SlicePoisson g E Y) (ht : 0 < t)

include w p ht in
theorem denseRange_shiftedL2 : DenseRange (b.shiftedL2 g.val ν t) := by
  have dense := a.denseRange_test4ToLp (b.probability ν) (p := 2) (by simp)
  refine dense.mono ?_
  rintro _ ⟨u,rfl⟩
  obtain ⟨v,⟨reg,eq⟩,_⟩ := Approx.exists_unique w ν p ht
    (u := u.val) (fun i => (u.property i).of_le (by norm_num))
  exact ⟨⟨v, reg⟩, b.shiftedL2_eq g.val ν t _ (a.test4ToContinuousMap u) eq⟩

include w p ht in
theorem exists_l2Resolvent :
    ∃ R : H →L[ℝ] H, ‖R‖ ≤ 1 ∧ (∀ u, WeakApprox ν g t u (R u)) ∧
      (∀ ξ, R (b.shiftedL2 g.val ν t ξ) = b.testL2 ν ξ) ∧ IsSelfAdjoint R := by
  obtain ⟨φ,rep⟩ := g.property
  obtain ⟨R,le,weak,act,symm,_⟩ := symmetric_resolvent (b.shiftedL2 g.val ν t) (b.testL2 ν)
    (rep.testL2_norm_le w ν ht.le) (rep.shiftedL2_symm w ν t) (denseRange_shiftedL2 w ν p ht)
  exact ⟨R,le,weak,act,symm⟩

/-- The classical data only enter the proof of density. -/
def l2Resolvent (p : SlicePoisson g E Y) (ht : 0 < t) : H →L[ℝ] H :=
  (exists_l2Resolvent w ν p ht).choose

theorem l2Resolvent_norm : ‖l2Resolvent w ν p ht‖ ≤ 1 :=
  (exists_l2Resolvent w ν p ht).choose_spec.1

theorem l2Resolvent_weak (u : H) : WeakApprox ν g t u (l2Resolvent w ν p ht u) :=
  (exists_l2Resolvent w ν p ht).choose_spec.2.1 u

theorem l2Resolvent_shift (ξ : a.Test) :
    l2Resolvent w ν p ht (b.shiftedL2 g.val ν t ξ) = b.testL2 ν ξ :=
  (exists_l2Resolvent w ν p ht).choose_spec.2.2.1 ξ

theorem l2Resolvent_selfAdjoint : IsSelfAdjoint (l2Resolvent w ν p ht) :=
  (exists_l2Resolvent w ν p ht).choose_spec.2.2.2

/-- Independent of the auxiliary Poisson spaces or chosen partition. -/
theorem weakApprox_iff_eq {u v : H} :
    WeakApprox ν g t u v ↔ v = l2Resolvent w ν p ht u :=
  ⟨fun weak => weak_solution_unique (denseRange_shiftedL2 w ν p ht) weak
    (l2Resolvent_weak w ν p ht u), fun e => e.symm ▸ l2Resolvent_weak w ν p ht u⟩

/-- Every classical solution represents the same L² output. -/
theorem l2Resolvent_classical (u : C(X, ℝ)) {v : X → ℝ} (hv : a.Twice v)
    (eq : Approx g t u v) :
    l2Resolvent w ν p ht (ContinuousMap.toLp 2 (b.probability ν) ℝ u) =
      b.testL2 ν ⟨v,hv⟩ := by
  rw [← b.shiftedL2_eq g.val ν t ⟨v,hv⟩ u eq, l2Resolvent_shift]

end LCMA
