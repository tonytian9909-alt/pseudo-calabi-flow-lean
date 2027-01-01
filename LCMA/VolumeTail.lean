module

public import LCMA.DiscreteBand

/-! # Restricting the scale range of Tian–Zheng Lemma 5.13

Discarding a fixed initial segment allows the top scale in (5.22)
to meet a later threshold. The loss is uniform in the pole, metric,
and number of retained scales.
-/
@[expose] public section
namespace LCMA
open MeasureTheory

/-- A bound for the first j + J nonnegative terms controls the next
J terms after discarding j. No comparison between volumes is needed. -/
theorem VolumeAverage.tail {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {D : ℝ → X → X → ℝ} {r : ℕ → ℝ} {n j J : ℕ} {L : ℝ}
    (avg : VolumeAverage μ D r n L (j+J)) (hr : ∀ i, 0 ≤ r i)
    (hl : 0 ≤ L) (hJ : 1 ≤ J) :
    VolumeAverage μ D (fun i => r (j+i)) n (L * ((j:ℝ)+1)) J := by
  intro z
  have bound := avg z
  rw [Finset.sum_range_add] at bound
  refine (le_add_of_nonneg_left ?_).trans (bound.trans ?_)
  · exact Finset.sum_nonneg fun i _ => Real.rpow_nonneg
      (div_nonneg (pow_nonneg (hr i) _) measureReal_nonneg) _
  · rw [Nat.cast_add, mul_assoc, add_mul, one_mul]
    apply mul_le_mul_of_nonneg_left _ hl
    exact add_le_add (le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast hJ)) le_rfl

/-- The index of the new top scale is chosen before any member of
the family or any length J. The geometric ratio stays unchanged. -/
theorem VolumeAverage.shrink {X H : Type*} [MeasurableSpace X] {μ : Measure X}
    {D : H → ℝ → X → X → ℝ} {P : H → Prop} {n : ℕ} {α r L S : ℝ}
    (ha : 0 < α) (ha₁ : α < 1) (hr : 0 < r) (hl : 0 ≤ L) (hs : 0 < S)
    (avg : ∀ h, P h → ∀ J : ℕ, 1 ≤ J → VolumeAverage μ (D h) (fun i => α^i*r) n L J) :
    ∃ q A : ℝ, 0 < q ∧ q ≤ S ∧ 0 ≤ A ∧
      ∀ h, P h → ∀ J : ℕ, 1 ≤ J → VolumeAverage μ (D h) (fun i => α^i*q) n A J := by
  obtain ⟨j,small⟩ := exists_pow_lt_of_lt_one (div_pos hs hr) ha₁
  refine ⟨α^j*r,L * ((j:ℝ)+1),mul_pos (pow_pos ha _) hr,((lt_div_iff₀ hr).mp small).le,
    mul_nonneg hl (add_nonneg (Nat.cast_nonneg _) zero_le_one),?_⟩
  intro h hp J hJ
  have shift : (fun i : ℕ => α^i * (α^j*r)) = fun i => α^(j+i)*r := by
    funext i
    rw [Nat.add_comm j i, pow_add, mul_assoc]
  rw [shift]
  exact (avg h hp (j+J) (hJ.trans (Nat.le_add_left _ _))).tail
    (fun i => (mul_pos (pow_pos ha i) hr).le) hl hJ

end LCMA
