module

public import Kahler.Heat.HeatBlockLate
public import Mathlib.Topology.ContinuousMap.Ordered
import Mathlib.Tactic.Linarith

/-! # A moment estimate for sums of nonnegative blocks

The bound for the later block times the earlier block uses the earlier
volume. No integral representation in time is needed. The mass coefficient
D and the kernel coefficient C are kept separate.
-/
@[expose] public section
noncomputable section
namespace Kahler.DiscreteBlock
open MeasureTheory Finset

variable {X : Type*} [TopologicalSpace X]

theorem eval_sum (U : ℕ → C(X,ℝ)) (J : ℕ) (x : X) :
    (∑ i ∈ range J, U i) x = ∑ i ∈ range J, U i x :=
  map_sum (ContinuousMap.evalCLM ℝ x) U (range J)

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {r V : ℕ → ℝ} {U : ℕ → C(X,ℝ)} {q C D a B : ℝ} {n J : ℕ}

private theorem lp (f : C(X,ℝ)) : MemLp f 2 μ :=
  f.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem moment_le (hq : 0 < q) (hi : q ≤ 1) (hr : ∀ i, 0 < r i) (hv : ∀ i, 0 < V i)
    (hc : 0 < C) (pos : ∀ j < J, 0 ≤ U j)
    (mass : ∀ j < J, (∫ x, U j x ∂μ) ≤ D * r j)
    (pair : ∀ j < J, ∀ i ≤ j, (∫ x, U j x * U i x ∂μ) ≤ D * r j * (C * r i / V i)) :
    (∫ x, (∑ i ∈ range J, U i) x ^ (1+q) ∂μ) ≤
      (1+q) * D * ∑ j ∈ range J, r j * (∑ i ∈ range (j+1), C * r i / V i) ^ q := by
  induction J with
  | zero => simp [Real.zero_rpow (add_pos one_pos hq).ne']
  | succ j ih =>
    let W := ∑ i ∈ range j, U i
    let A := ∑ i ∈ range (j+1), C * r i / V i
    have ha : 0 < A := sum_pos
      (fun i _ => div_pos (mul_pos hc (hr i)) (hv i)) (nonempty_range_iff.mpr (by omega))
    have hw : 0 ≤ W := by
      intro x
      change 0 ≤ (∑ i ∈ range j, U i) x
      rw [eval_sum]
      exact sum_nonneg fun i h => pos i (Nat.lt_succ_of_lt (mem_range.mp h)) x
    have pow : (∫ x, U j x * (W x + U j x) ∂μ) ≤ D * r j * A := by
      have e (x : X) : W x + U j x = ∑ i ∈ range (j+1), U i x := by
        rw [sum_range_succ, ← eval_sum]
      simp_rw [e, mul_sum]
      rw [integral_finsetSum (range (j+1)) (f := fun i x => U j x * U i x)
        (fun i _ => (lp (U j)).integrable_mul (lp (U i)))]
      unfold A
      rw [mul_sum]
      exact sum_le_sum fun i h => pair j (Nat.lt_succ_self _) i (Nat.le_of_lt_succ (mem_range.mp h))
    have est := HeatBlockMoment.increase hq hi ha (lp W) (lp (U j))
      (ae_of_all _ fun x => hw x) (ae_of_all _ fun x => pos j (Nat.lt_succ_self _) x)
      (mass j (Nat.lt_succ_self _)) pow
    have last := ih (fun i h => pos i (Nat.lt_succ_of_lt h))
      (fun i h => mass i (Nat.lt_succ_of_lt h)) (fun i h => pair i (Nat.lt_succ_of_lt h))
    rw [sum_range_succ, sum_range_succ, mul_add]
    exact est.trans (add_le_add last (le_of_eq (by simp only [A,mul_assoc])))

theorem critical (hn : 2 ≤ n) (ha : a < 1) (hr : ∀ i, 0 < r i) (hv : ∀ i, 0 < V i)
    (step : ∀ i, r (i+1) ≤ a * r i) (hc : 0 < C) (hd : 0 ≤ D)
    (pos : ∀ j < J, 0 ≤ U j) (mass : ∀ j < J, (∫ x, U j x ∂μ) ≤ D * r j)
    (pair : ∀ j < J, ∀ i ≤ j, (∫ x, U j x * U i x ∂μ) ≤ D * r j * (C * r i / V i))
    (avg : (∑ i ∈ range J, (r i ^ n / V i) ^ ((n:ℝ)-1)⁻¹) ≤ B * J) :
    let q := ((n:ℝ)-1)⁻¹
    (∫ x, (∑ i ∈ range J, U i) x ^ (1+q) ∂μ) ≤
      ((1+q) * D * (C^q / (1-a)) * B) * J := by
  intro q
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hq : 0 < q := inv_pos.mpr (by linarith)
  have hi : q ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  refine (moment_le hq hi hr hv hc pos mass pair).trans ?_
  have sum := HeatBlock.sum_le J hn ha hc.le hr hv step
  have nn := div_nonneg (Real.rpow_nonneg hc.le q) (sub_nonneg.mpr ha.le)
  refine (mul_le_mul_of_nonneg_left
    (sum.trans (mul_le_mul_of_nonneg_left avg nn)) (mul_nonneg (add_pos one_pos hq).le hd)).trans_eq ?_
  simp only [q,mul_assoc]

/-- Pair a nonnegative continuous sum with signed Lⁿ data. The moment
coefficient and the number of blocks split under the final root. -/
theorem pairing_of_moment {F : C(X,ℝ)} (hn : 2 ≤ n) (pos : 0 ≤ F) {A : ℝ}
    (ha : 0 ≤ A) (bound : (∫ x, F x ^ (1+((n:ℝ)-1)⁻¹) ∂μ) ≤ A * J)
    {h : X → ℝ} (mem : MemLp h n μ) :
    |∫ x, h x * F x ∂μ| ≤ A ^ (((n:ℝ)-1)/n) * lpNorm h n μ * (J:ℝ)^(((n:ℝ)-1)/n) := by
  obtain ⟨conj,_,exp⟩ := HeatBlock.exponents hn
  have dim : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hnp : 0 < (n:ℝ) := by linarith
  have mh : MemLp h (ENNReal.ofReal n) μ := by simpa using mem
  have mf : MemLp F (ENNReal.ofReal (1+((n:ℝ)-1)⁻¹)) μ :=
    F.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have est := integral_mul_norm_le_Lp_mul_Lq conj mh mf
  have norm : (∫ x, ‖h x‖ ^ (n:ℝ) ∂μ) ^ (1/(n:ℝ)) = lpNorm h n μ := by
    rw [← ENNReal.ofReal_natCast,lpNorm_eq_integral_norm_rpow_toReal
      (ENNReal.ofReal_pos.mpr hnp).ne' ENNReal.ofReal_ne_top mem.aestronglyMeasurable,
      ENNReal.toReal_ofReal hnp.le,one_div]
  have first := norm_integral_le_integral_norm (μ := μ) (fun x => h x * F x)
  simp only [norm_mul] at first
  rw [← Real.norm_eq_abs, mul_comm _ (lpNorm h _ _), mul_assoc]
  refine first.trans (est.trans ?_)
  rw [norm,exp]
  simp_rw [Real.norm_of_nonneg (show 0 ≤ F _ from pos _)]
  have cmp := Real.rpow_le_rpow (integral_nonneg fun x => Real.rpow_nonneg (pos x) _) bound
    (div_nonneg (by linarith : 0 ≤ (n:ℝ)-1) hnp.le)
  rw [Real.mul_rpow ha (Nat.cast_nonneg _)] at cmp
  exact mul_le_mul_of_nonneg_left cmp lpNorm_nonneg

end Kahler.DiscreteBlock
