module

public import LCMA.L2Order
import Kahler.ContinuousLpExtension

/-! # A continuous representative for continuous resolvent data

Tian–Zheng §5, Step 4. Extend from fourth-order data in the uniform
norm using order and constants. The representative still solves the
transposed equation and the operator norm has no dependence on t.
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

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  (p : SlicePoisson g E Y) (ht : 0 < t)

local notation "J" => ContinuousMap.toLp 2 (b.probability ν) ℝ
local notation "R" => l2Resolvent w ν p ht

theorem exists_continuousResolvent :
    ∃ S : C(X, ℝ) →L[ℝ] C(X, ℝ), ‖S‖ ≤ 1 ∧ ∀ f, R (J f) = J (S f) := by
  refine continuousLpExtension (b.probability ν) R
    (fun _ _ => l2Resolvent_sup_le w ν p ht) (a.denseRange_test4.mono ?_)
  rintro _ ⟨u,rfl⟩
  obtain ⟨v,⟨reg,eq⟩,_⟩ := Approx.exists_unique w ν p ht
    (u := u.val) (fun i => (u.property i).of_le (by norm_num))
  exact ⟨⟨v, a.continuous_test reg⟩, l2Resolvent_classical w ν p ht (a.test4ToContinuousMap u) reg eq⟩

def continuousResolvent (p : SlicePoisson g E Y) (ht : 0 < t) : C(X, ℝ) →L[ℝ] C(X, ℝ) :=
  (exists_continuousResolvent w ν p ht).choose

local notation "S" => continuousResolvent w ν p ht

theorem continuousResolvent_norm : ‖S‖ ≤ 1 :=
  (exists_continuousResolvent w ν p ht).choose_spec.1

theorem continuousResolvent_toLp (f : C(X, ℝ)) : R (J f) = J (S f) :=
  (exists_continuousResolvent w ν p ht).choose_spec.2 f

theorem continuousResolvent_mono : Monotone S :=
  fun _ _ => l2Resolvent_le w ν p ht (continuousResolvent_toLp w ν p ht _)
    (continuousResolvent_toLp w ν p ht _)

theorem continuousResolvent_const (c : ℝ) :
    S (ContinuousMap.const X c) = ContinuousMap.const X c := by
  apply ContinuousMap.toLp_injective (p := 2) (𝕜 := ℝ) (b.probability ν)
  rw [← continuousResolvent_toLp, l2Resolvent_const]

theorem continuousResolvent_classical (u v : C(X, ℝ)) (hv : a.Twice v)
    (eq : Approx g t u v) : S u = v := by
  apply ContinuousMap.toLp_injective (p := 2) (𝕜 := ℝ) (b.probability ν)
  rw [← continuousResolvent_toLp]
  exact l2Resolvent_classical w ν p ht u hv eq

end LCMA
