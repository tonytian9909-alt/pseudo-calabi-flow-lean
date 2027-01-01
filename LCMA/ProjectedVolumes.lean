module

public import Kahler.CapacityIncrement
public import Kahler.Heat.HeatBlockLate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Projected capacities and the critical heat moment

Tian–Zheng, §5.4.1–2, (5.34) to (5.22) to (5.35b). At each fixed
center the relative capacity is bounded above by C Vⱼ/rⱼⁿ. The terminal
ambient inverse capacity is bounded by L J. The resulting prefactor
depends only on these two constants and the dimension.
-/
@[expose] public section
noncomputable section
namespace LCMA.ProjectedVolumes
open Kahler InverseCapacity MeasureTheory
open scoped RealInnerProductSpace

variable {X : Type*} [MeasurableSpace X] {n J : ℕ} {r V : ℕ → ℝ} {C L : ℝ}

/-- Only data through the terminal scale are required. The ambient
measure operator MA acts on the projected ball of dimension n−1.
The relative capacity in each consecutive pair is denoted by c. -/
structure Chain (MA : (X → ℝ) → Measure X) (n : ℕ) (r V : ℕ → ℝ) (C : ℝ)
    (J : ℕ) (h : ℕ → X → ℝ) (E c : ℕ → ℝ) : Prop where
  extremal : ∀ j ≤ J, Extremal MA (n-1) (h j) (E j)
  positive : ∀ j < J, 0 < c j
  relative : ∀ j < J, c j ≤ C * V j / r j ^ n
  envelopes : ∀ j < J, ∃ (P : X → ℝ) (F : Set X),
    Obstacle MA (n-1) (h j) (h (j+1)) P F (radius (n-1) (E j)) (height (n-1) (c j)) (c j)

/-- No volume lower bound at an individual scale enters this constant. -/
def factor (n : ℕ) (C : ℝ) := ((n:ℝ) * C) ^ ((n:ℝ) - 1)⁻¹

namespace Chain
variable {MA : (X → ℝ) → Measure X} {h : ℕ → X → ℝ} {E c : ℕ → ℝ}
  (p : Chain MA n r V C J h E c)
include p

theorem volume_step (hn : 2 ≤ n) (hc : 0 < C) {j : ℕ} (hj : j < J)
    (hr : 0 < r j) (hv : 0 < V j) :
    (r j ^ n / V j) ^ ((n:ℝ)-1)⁻¹ ≤
      factor n C * (radius (n-1) (E (j+1)) - radius (n-1) (E j)) := by
  have hN : 0 < n-1 := by omega
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨P,F,obs⟩ := p.envelopes j hj
  have inc := increment hN (p.positive j hj) (p.extremal j hj.le)
    (p.extremal (j+1) hj) obs
  have cast : ((n-1 : ℕ) : ℝ) = (n:ℝ)-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
  have m : ((n-1 : ℕ) : ℝ) + 1 = n := by rw [cast,sub_add_cancel]
  have cmp : (((n-1 : ℕ) : ℝ) + 1) * c j ≤ (n:ℝ) * C / (r j ^ n / V j) := by
    rw [m]
    apply (mul_le_mul_of_nonneg_left (p.relative j hj) hp.le).trans_eq
    field_simp
  have pos := p.positive j hj
  have bound := scale_bound hN (by positivity) (by positivity) (by positivity) cmp
  change _ ≤ _ * height (n-1) (c j) at bound
  rw [cast] at bound
  exact bound.trans (mul_le_mul_of_nonneg_left (le_sub_iff_add_le'.mpr inc)
    (Real.rpow_nonneg (mul_pos hp hc).le _))

/-- Telescope with both endpoints retained. -/
theorem sum_le (hn : 2 ≤ n) (hc : 0 < C)
    (hr : ∀ i < J, 0 < r i) (hv : ∀ i < J, 0 < V i) :
    (∑ i ∈ Finset.range J, (r i ^ n / V i) ^ ((n:ℝ)-1)⁻¹) ≤
      factor n C * (radius (n-1) (E J) - radius (n-1) (E 0)) := by
  have s := Finset.sum_le_sum (s := Finset.range J) fun i hi =>
    p.volume_step hn hc (Finset.mem_range.mp hi) (hr i (Finset.mem_range.mp hi))
      (hv i (Finset.mem_range.mp hi))
  rw [← Finset.mul_sum, Finset.sum_range_sub (fun j => radius (n-1) (E j))] at s
  exact s

theorem average (hn : 2 ≤ n) (hc : 0 < C)
    (hr : ∀ i < J, 0 < r i) (hv : ∀ i < J, 0 < V i)
    (last : radius (n-1) (E J) ≤ L * J) :
    (∑ i ∈ Finset.range J, (r i ^ n / V i) ^ ((n:ℝ)-1)⁻¹) ≤ (factor n C * L) * J := by
  rw [mul_assoc]
  refine (p.sum_le hn hc hr hv).trans (mul_le_mul_of_nonneg_left ?_ ?_)
  · exact (sub_le_self _ (radius_pos _ (p.extremal 0 (Nat.zero_le _)).pos).le).trans last
  · exact Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg _) hc.le) _

/-- The projected ball and the heat space may have different dimensions
and measures. No capacity, center or number of blocks occurs in the
prefactor after the terminal estimate. -/
theorem late {M : Type*} [MeasurableSpace M] {μ : Measure M} [IsProbabilityMeasure μ]
    {u : ℝ → Lp ℝ 2 μ} {f : M → ℝ} {a K ε : ℝ} (profile : HeatBlock.Profile r u)
    (hn : 2 ≤ n) (ha : a < 1) (hK : 0 < K) (hc : 0 < C) (hl : 0 ≤ L)
    (hv : ∀ i, 0 < V i) (step : ∀ i, r (i+1) ≤ a * r i)
    (cross : HeatBlock.CrossBound r V u K J) (last : radius (n-1) (E J) ≤ L * J)
    (hf : MemLp f 2 μ) (mem : MemLp f n μ) (nn : ∀ x, 0 ≤ f x)
    (lo : r J ≤ ε) (hi : ε ≤ r 0) :
    (∫ s in ε..r 0, ⟪u s,hf.toLp f⟫) ≤
      HeatBlock.lateConstant n a K (factor n C * L) * lpNorm f n μ *
        (J:ℝ)^(((n:ℝ)-1)/n) :=
  profile.late hn ha hK (mul_nonneg (Real.rpow_nonneg
    (mul_nonneg (Nat.cast_nonneg _) hc.le) _) hl) hv step cross
    (p.average hn hc (fun i _ => profile.radius i) (fun i _ => hv i) last) hf mem nn lo hi

end Chain
end LCMA.ProjectedVolumes
