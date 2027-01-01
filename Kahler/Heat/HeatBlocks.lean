module

public import Kahler.CenteredL2
public import Kahler.L2PositiveCone
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Time integrals of positive L² paths at decreasing scales

The path may be singular at zero. The discrete partial integral at j
runs from rⱼ up to r₀, adding the next, earlier interval at each step.
All inner product bounds use the same sequence of volumes.
-/
@[expose] public section
noncomputable section
namespace Kahler.HeatBlock
open Set MeasureTheory
open scoped RealInnerProductSpace

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {r : ℕ → ℝ} {u : ℝ → Lp ℝ 2 μ}
local notation "H" => Lp ℝ 2 μ

def block (r : ℕ → ℝ) (u : ℝ → H) (j : ℕ) : H :=
  ∫ s in r (j+1)..r j, u s

def total (r : ℕ → ℝ) (u : ℝ → H) (j : ℕ) : H :=
  ∫ s in r j..r 0, u s

structure Profile (r : ℕ → ℝ) (u : ℝ → H) : Prop where
  radius : ∀ i, 0 < r i
  anti : Antitone r
  cont : ContinuousOn u (Ioc 0 (r 0))
  pos : ∀ s ∈ Ioc 0 (r 0), 0 ≤ u s
  mass : ∀ s ∈ Ioc 0 (r 0), (∫ x, u s x ∂μ) ≤ 1

namespace Profile
variable (p : Profile (μ := μ) r u)
include p

theorem inside {i j : ℕ} : Icc (r j) (r i) ⊆ Ioc 0 (r 0) :=
  fun _ hx => ⟨(p.radius _).trans_le hx.1,hx.2.trans (p.anti (Nat.zero_le _))⟩

theorem int {i j : ℕ} (h : i ≤ j) : IntervalIntegrable u volume (r j) (r i) :=
  (p.cont.mono p.inside).intervalIntegrable_of_Icc (p.anti h)

theorem pairing {i j : ℕ} (h : i ≤ j) (v : H) :
    ⟪v,∫ s in r j..r i, u s⟫ = ∫ s in r j..r i, ⟪v,u s⟫ :=
  ((innerSL ℝ v).intervalIntegral_comp_comm (p.int h)).symm

theorem positive {i j : ℕ} (h : i ≤ j) :
    0 ≤ ∫ s in r j..r i, u s := by
  apply (l2_nonneg_iff_inner_nonneg _).mpr
  intro v hv
  rw [p.pairing h]
  exact intervalIntegral.integral_nonneg (p.anti h) fun s hs =>
    (l2_nonneg_iff_inner_nonneg _).mp (p.pos s (p.inside hs)) v hv

theorem total_add (j : ℕ) : total r u j + block r u j = total r u (j+1) := by
  rw [add_comm]
  exact intervalIntegral.integral_add_adjacent_intervals (p.int (Nat.le_succ _))
    (p.int (Nat.zero_le _))

theorem sum (J : ℕ) : (∑ i ∈ Finset.range J, block r u i) = total r u J := by
  induction J with
  | zero => simp [total]
  | succ j ih => rw [Finset.sum_range_succ,ih,p.total_add]

theorem block_mass [IsProbabilityMeasure μ] (j : ℕ) :
    (∫ x, block r u j x ∂μ) ≤ r j := by
  have le := p.anti (Nat.le_succ j)
  rw [← meanL2_apply,block,← (meanL2 μ).intervalIntegral_comp_comm (p.int (Nat.le_succ j))]
  have c := (meanL2 μ).continuous.comp_continuousOn (p.cont.mono (p.inside (i := j) (j := j+1)))
  refine (intervalIntegral.integral_mono_on le (c.intervalIntegrable_of_Icc le)
    (intervalIntegrable_const (c := (1:ℝ))) ?_).trans ?_
  · intro s hs
    rw [Function.comp_apply,meanL2_apply]
    exact p.mass s (p.inside hs)
  · rw [intervalIntegral.integral_const,smul_eq_mul,mul_one]
    exact sub_le_self _ (p.radius _).le

theorem block_le {i : ℕ} {v : H} {A : ℝ} (ha : 0 ≤ A)
    (cap : ∀ s ∈ Icc (r (i+1)) (r i), ⟪v,u s⟫ ≤ A) :
    ⟪v,block r u i⟫ ≤ r i * A := by
  have le := p.anti (Nat.le_succ i)
  have ci := (p.cont.mono (p.inside (i := i) (j := i+1)))
  rw [block,p.pairing (Nat.le_succ i)]
  refine (intervalIntegral.integral_mono_on le
    ((continuousOn_const.inner ci).intervalIntegrable_of_Icc le)
    (intervalIntegrable_const (c := A)) cap).trans ?_
  rw [intervalIntegral.integral_const,smul_eq_mul]
  exact mul_le_mul_of_nonneg_right (sub_le_self _ (p.radius _).le) ha

/-- Use the earlier time in block j and the later time in block i.
The diagonal estimate is required at the later scale i only. -/
theorem cross {i j : ℕ} {A : ℝ} (ha : 0 ≤ A)
    (cap : ∀ s ∈ Icc (r (i+1)) (r i), ∀ t ∈ Icc (r (j+1)) (r j), ⟪u s,u t⟫ ≤ A) :
    ⟪block r u j,block r u i⟫ ≤ r j * (r i * A) := by
  rw [real_inner_comm]
  apply p.block_le (mul_nonneg (p.radius i).le ha)
  intro t ht
  rw [real_inner_comm]
  apply p.block_le ha
  intro s hs
  rw [real_inner_comm]
  exact cap s hs t ht

theorem block_total {j : ℕ} {A : ℕ → ℝ} (ha : ∀ i, 0 ≤ A i)
    (cap : ∀ i ≤ j, ∀ s ∈ Icc (r (i+1)) (r i), ∀ t ∈ Icc (r (j+1)) (r j),
      ⟪u s,u t⟫ ≤ A i) :
    ⟪block r u j,total r u (j+1)⟫ ≤ r j * ∑ i ∈ Finset.range (j+1), r i * A i := by
  rw [← p.sum,inner_sum,Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi =>
    p.cross (ha i) (cap i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))

end Profile
end Kahler.HeatBlock
