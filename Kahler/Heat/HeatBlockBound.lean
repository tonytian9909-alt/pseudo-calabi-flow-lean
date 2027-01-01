module

public import Kahler.Heat.HeatBlocks
public import Kahler.Heat.HeatBlockMoment
public import Kahler.Heat.HeatBlockSum
import Mathlib.Tactic.Linarith

/-! # Discrete time-integrated estimate at the critical exponent

An alternative to differentiating the moment in Tian–Zheng (5.41).
Use the mass and the pairing of each new block with the enlarged
sum. No supremum over spatial centers is taken at intermediate scales.
-/
@[expose] public section
noncomputable section
namespace Kahler.HeatBlock
open MeasureTheory Set
open scoped RealInnerProductSpace

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {r V : ℕ → ℝ} {u : ℝ → Lp ℝ 2 μ} {a C q B : ℝ} {n J : ℕ}

/-- Upper bound for two times in the triangle of scale pairs.
It suffices to bound the diagonal of the heat kernel at their sum. -/
def CrossBound (r V : ℕ → ℝ) (u : ℝ → Lp ℝ 2 μ) (C : ℝ) (J : ℕ) : Prop :=
  ∀ j < J, ∀ i ≤ j, ∀ s ∈ Icc (r (i+1)) (r i), ∀ t ∈ Icc (r (j+1)) (r j),
    ⟪u s,u t⟫ ≤ C / V i

namespace Profile
variable (p : Profile (μ := μ) r u)
include p

theorem moment_step (hq : 0 < q) (hi : q ≤ 1) (hv : ∀ i, 0 < V i) (hc : 0 < C)
    (cap : CrossBound r V u C J) {j : ℕ} (hj : j < J) :
    (∫ x, total r u (j+1) x ^ (1+q) ∂μ) ≤
      (∫ x, total r u j x ^ (1+q) ∂μ) +
        (1+q) * r j * (∑ i ∈ Finset.range (j+1), C * r i / V i) ^ q := by
  let U := total r u j
  let W := block r u j
  let A := ∑ i ∈ Finset.range (j+1), C * r i / V i
  have ha : 0 < A := Finset.sum_pos
    (fun i _ => div_pos (mul_pos hc (p.radius i)) (hv i)) (Finset.nonempty_range_iff.mpr (by omega))
  have hu := (Lp.coeFn_nonneg U).mpr (p.positive (Nat.zero_le j))
  have hw := (Lp.coeFn_nonneg W).mpr (p.positive (Nat.le_succ j))
  have ae : ⇑(total r u (j+1)) =ᵐ[μ] fun x => U x + W x := by
    rw [← p.total_add]
    exact Lp.coeFn_add U W
  have inner := p.block_total (A := fun i => C / V i)
    (fun i => (div_pos hc (hv i)).le) (cap j hj)
  have pair : (∫ x, W x * (U x + W x) ∂μ) ≤ r j * A := by
    refine le_trans (le_of_eq ?_) (inner.trans_eq ?_)
    · rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [ae] with x hx
      rw [Real.inner_apply,hx]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_div_assoc,mul_comm]
  have est := HeatBlockMoment.increase hq hi ha (Lp.memLp U) (Lp.memLp W)
    hu hw (p.block_mass j) pair
  apply le_trans _ est
  apply le_of_eq
  exact integral_congr_ae (ae.mono fun x hx => congrArg (· ^ (1+q)) hx)

theorem moment_le (hq : 0 < q) (hi : q ≤ 1) (hv : ∀ i, 0 < V i) (hc : 0 < C)
    (cap : CrossBound r V u C J) :
    (∫ x, total r u J x ^ (1+q) ∂μ) ≤
      (1+q) * ∑ j ∈ Finset.range J, r j * (∑ i ∈ Finset.range (j+1), C * r i / V i) ^ q := by
  induction J with
  | zero =>
    have z : ⇑(total r u 0) =ᵐ[μ] (fun _ => (0:ℝ)) :=
      Lp.eq_zero_iff_ae_eq_zero.mp (by simp [total])
    have eq : (∫ x, total r u 0 x ^ (1+q) ∂μ) = ∫ _ : X, (0:ℝ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [z] with x hx
      rw [hx,Real.zero_rpow (add_pos one_pos hq).ne']
    simp [eq]
  | succ j ih =>
    rw [Finset.sum_range_succ,mul_add,← mul_assoc _ (r j)]
    exact (p.moment_step hq hi hv hc cap (Nat.lt_succ_self j)).trans
      (add_le_add (ih fun k hk => cap k (Nat.lt_succ_of_lt hk)) le_rfl)

/-- A single averaged volume bound at J suffices. The prefactor
depends on the dimension and the comparison constants, not on J. -/
theorem critical (hn : 2 ≤ n) (ha : a < 1) (hc : 0 < C) (hv : ∀ i, 0 < V i)
    (step : ∀ j, r (j+1) ≤ a * r j) (cap : CrossBound r V u C J)
    (avg : (∑ i ∈ Finset.range J, (r i ^ n / V i) ^ ((n:ℝ)-1)⁻¹) ≤ B * J) :
    let q := ((n:ℝ)-1)⁻¹
    (∫ x, total r u J x ^ (1+q) ∂μ) ≤ ((1+q) * (C ^ q / (1-a)) * B) * J := by
  intro q
  have dim : (2:ℝ) ≤ n := by exact_mod_cast hn
  have h : 1 ≤ (n:ℝ)-1 := by linarith
  have hq : 0 < q := inv_pos.mpr (zero_lt_one.trans_le h)
  have hi : q ≤ 1 := inv_le_one_of_one_le₀ h
  refine (p.moment_le hq hi hv hc cap).trans ?_
  have sum := sum_le J hn ha hc.le p.radius hv step
  have nn := div_nonneg (Real.rpow_nonneg hc.le q) (sub_nonneg.mpr ha.le)
  refine (mul_le_mul_of_nonneg_left
    (sum.trans (mul_le_mul_of_nonneg_left avg nn)) (add_pos one_pos hq).le).trans_eq ?_
  simp only [q,mul_assoc]

end Profile
end Kahler.HeatBlock
