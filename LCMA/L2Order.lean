module

public import LCMA.L2Resolvent
import Kahler.Heat.HeatLinearity

/-! # Order and constants for the LCMA resolvent

Tian–Zheng (4.27). Apply the classical minimum principle to nonnegative
fourth-order data, then pass to the closed positive cone of L². Only when
both outputs admit continuous representatives do we make a pointwise
comparison, using full support of the background probability measure.
-/

@[expose] public section
noncomputable section
namespace LCMA
open Kahler Kahler.ComplexCover MeasureTheory

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover ι κ X} {b : a.Potential} {g : b.SameClass} {t : ℝ}
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
  {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  (p : SlicePoisson g E Y) (ht : 0 < t)

local notation "H" => Lp ℝ 2 (b.probability ν)
local notation "J" => ContinuousMap.toLp 2 (b.probability ν) ℝ
local notation "R" => l2Resolvent w ν p ht

theorem l2Resolvent_nonneg {u : H} (hu : 0 ≤ u) : 0 ≤ R u := by
  refine a.induction_nonneg_test4ToLp (b.probability ν) (by simp)
    (P := fun f => 0 ≤ R f) (isClosed_le continuous_const (R).continuous) ?_ hu
  intro f hf
  obtain ⟨v,⟨hv,eq⟩,_⟩ := Approx.exists_unique w ν p ht
    (u := f.val) (fun i => (f.property i).of_le (by norm_num))
  have nonneg : ∀ x, 0 ≤ v x := by
    refine g.val.minimum w ν hv ?_
    intro x hx
    have neg := sub_neg.mpr (hx.trans_le (hf x))
    rw [← eq x, sub_sub_cancel] at neg
    exact neg_of_mul_neg_right (neg_of_mul_neg_right neg ht.le) (Real.exp_pos _).le
  change 0 ≤ R (J (a.test4ToContinuousMap f))
  rw [l2Resolvent_classical w ν p ht _ hv eq]
  apply (Lp.coeFn_nonneg _).mp
  filter_upwards [b.testL2_ae ν ⟨v,hv⟩] with x hx
  exact (nonneg x).trans_eq hx.symm

theorem l2Resolvent_mono : Monotone R := by
  intro u v h
  have pos := l2Resolvent_nonneg w ν p ht (sub_nonneg.mpr h)
  rwa [map_sub, sub_nonneg] at pos

theorem l2Resolvent_const (c : ℝ) :
    R (J (ContinuousMap.const X c)) = J (ContinuousMap.const X c) := by
  have reg : a.Twice (fun _ => c) := fun _ => contDiffOn_const
  exact l2Resolvent_classical w ν p ht (ContinuousMap.const X c) reg
    (fun x => by rw [g.val.laplacian_const, mul_zero, mul_zero, sub_zero]; rfl)

/-- Full support turns an L² order comparison into pointwise comparison. -/
theorem l2Resolvent_le {f₁ f₂ g₁ g₂ : C(X, ℝ)}
    (h₁ : R (J f₁) = J g₁) (h₂ : R (J f₂) = J g₂) (h : f₁ ≤ f₂) : g₁ ≤ g₂ := by
  have le : J f₁ ≤ J f₂ := by
    apply (Lp.coeFn_le _ _).mp
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (b.probability ν) f₁,
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (b.probability ν) f₂] with x h₁' h₂'
    exact h₁'.trans_le ((h x).trans_eq h₂'.symm)
  have out := l2Resolvent_mono w ν p ht le
  rw [h₁,h₂] at out
  have almost : ∀ᵐ x ∂b.probability ν, g₁ x ≤ g₂ x := by
    filter_upwards [(Lp.coeFn_le _ _).mpr out,
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (b.probability ν) g₁,
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (b.probability ν) g₂] with x h' h₁' h₂'
    exact h₁'.symm.trans_le (h'.trans_eq h₂')
  intro x
  exact (isClosed_le g₁.continuous g₂.continuous).closure_subset (Measure.dense_of_ae almost x)

theorem l2Resolvent_sup_le {f v : C(X, ℝ)} (e : R (J f) = J v) :
    ‖v‖ ≤ ‖f‖ := by
  have bound (x : X) : -‖f‖ ≤ f x ∧ f x ≤ ‖f‖ :=
    abs_le.mp (f.norm_coe_le_norm x)
  have lo := l2Resolvent_le w ν p ht (l2Resolvent_const w ν p ht (-‖f‖)) e
    (fun x => (bound x).1)
  have hi := l2Resolvent_le w ν p ht e (l2Resolvent_const w ν p ht ‖f‖)
    (fun x => (bound x).2)
  exact (v.norm_le (norm_nonneg f)).mpr fun x => abs_le.mpr ⟨lo x, hi x⟩

end LCMA
