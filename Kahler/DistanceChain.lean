module

public import Kahler.ChartDistance
import Kahler.ChartSpeed
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Propagating an oscillation bound along chart chains

Cut at prescribed accumulated costs, even if the cut is interior to an
edge. A strict upper bound for the infimum is enough to find a suitable
chain, so neither minimizing geodesics nor compactness are required.
-/

@[expose] public section
namespace Kahler
open Set

namespace Chain
variable {X : Type*} {w : X → X → ℝ → Prop}

/-- A chain can be cut at any assigned cost if its edges can be cut. -/
theorem cut (split : ∀ {x y : X} {r s : ℝ}, 0 ≤ r → 0 ≤ s → w x y (r+s) →
    ∃ z, w x z r ∧ w z y s) {x y : X} {L r s : ℝ} (p : Chain w x y L)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (sum : r + s = L) :
    ∃ z, Chain w x z r ∧ Chain w z y s := by
  induction p generalizing r s with
  | refl x =>
    have er : r = 0 := by linarith
    have es : s = 0 := by linarith
    rw [er, es]
    exact ⟨x, .refl x, .refl x⟩
  | edge _ e =>
    rw [← sum] at e
    obtain ⟨z, a, b⟩ := split hr hs e
    exact ⟨z, .edge hr a, .edge hs b⟩
  | reverse _ ih =>
    obtain ⟨z, a, b⟩ := ih hs hr ((add_comm _ _).trans sum)
    exact ⟨z, b.reverse, a.reverse⟩
  | @append x y z u v p q ih jh =>
    rcases le_total r u with h|h
    · obtain ⟨a, f, g⟩ := ih hr (sub_nonneg.mpr h) (by ring)
      exact ⟨a, f, by rw [show s = u - r + v by linarith]; exact g.append q⟩
    · obtain ⟨a, f, g⟩ := jh (sub_nonneg.mpr h) hs (by linarith)
      exact ⟨a, by rw [show r = u + (r - u) by ring]; exact p.append f, g⟩

/-- The local estimate holds for maps into any pseudometric space.
The extra step makes the upper bound strict even at an integral ratio. -/
theorem map_dist_le_of_cut [PseudoMetricSpace X] {Y : Type*} [PseudoMetricSpace Y]
    (split : ∀ {x y : X} {r s : ℝ}, 0 ≤ r → 0 ≤ s → w x y (r+s) →
      ∃ z, w x z r ∧ w z y s)
    (base : ∀ x y, IsGLB {L | Chain w x y L} (dist x y))
    {r M : ℝ} (hr : 0 < r) (hm : 0 ≤ M) {f : X → Y}
    (h : ∀ x y, dist x y ≤ r → dist (f x) (f y) ≤ M) (x y : X) :
    dist (f x) (f y) ≤ (1 + dist x y / r) * M := by
  have count (n : ℕ) (x : X) (lt : dist x y < n * r) :
      dist (f x) (f y) ≤ n * M := by
    induction n generalizing x with
    | zero =>
      rw [Nat.cast_zero, zero_mul] at lt
      exact (dist_nonneg.not_gt lt).elim
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul] at lt ⊢
      rcases le_total (dist x y) r with near|far
      · exact (h x y near).trans (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hm))
      obtain ⟨L, p, lo, hi⟩ := (base x y).exists_between lt
      obtain ⟨z, left, right⟩ := cut split p hr.le (sub_nonneg.mpr (far.trans lo)) (by ring)
      have rem : dist z y < n * r :=
        ((base z y).1 right).trans_lt (sub_lt_iff_lt_add.mpr hi)
      rw [add_comm]
      exact (dist_triangle _ (f z) _).trans (add_le_add (h x z ((base x z).1 left)) (ih z rem))
  let n := ⌊dist x y / r⌋₊ + 1
  have lt : dist x y < n * r := by
    rw [← div_lt_iff₀ hr]
    simpa only [n, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (dist x y / r)
  refine (count n x lt).trans (mul_le_mul_of_nonneg_right ?_ hm)
  rw [show (n : ℝ) = ⌊dist x y / r⌋₊ + (1 : ℝ) by simp [n], add_comm]
  exact add_le_add_right (Nat.floor_le (div_nonneg dist_nonneg hr.le)) 1

end Chain

namespace ComplexCover.Potential
variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι]

/-- A prescribed split of the speed bound is realized by subdividing the
straight segment with the same ratio in the original chart. -/
theorem step_cut [TopologicalSpace X] {a : ComplexCover ι κ X} {b : a.Potential}
    {x y : X} {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (e : b.step x y (r+s)) :
    ∃ z, b.step x z r ∧ b.step z y s := by
  rcases hr.eq_or_lt with eq|pos
  · subst r
    rw [zero_add] at e
    exact ⟨x, b.step_refl x, e⟩
  have hl := add_pos_of_pos_of_nonneg pos hs
  obtain ⟨i, z, v, rfl, rfl, seg⟩ := e
  have part (c d : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d) (cap : c+d ≤ 1) :
      b.step (a.e i (z + c • v)) (a.e i (z + (c+d) • v)) (d * (r+s)) := by
    refine ⟨i, z + c • v, d • v, rfl, by rw [add_smul, add_assoc], fun t ht => ?_⟩
    rw [smul_smul, add_assoc, ← add_smul]
    have inside : c + t * d ∈ Icc (0 : ℝ) 1 :=
      ⟨add_nonneg hc (mul_nonneg ht.1 hd),
        (add_le_add_right (mul_le_of_le_one_left hd ht.2) c).trans cap⟩
    obtain ⟨src, speed⟩ := seg _ inside
    refine ⟨src, ?_⟩
    rw [← b.speed_sq src, speed_smul, abs_of_nonneg hd, mul_pow, mul_pow]
    rw [← b.speed_sq src] at speed
    exact mul_le_mul_of_nonneg_left speed (sq_nonneg d)
  let t := r / (r+s)
  have ht : t ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hr hl.le, (div_le_one hl).mpr (le_add_of_nonneg_right hs)⟩
  have eq : t * (r+s) = r := div_mul_cancel₀ _ hl.ne'
  refine ⟨a.e i (z + t • v), ?_, ?_⟩
  · simpa only [zero_smul, add_zero, zero_add, eq] using
      part 0 t le_rfl ht.1 (by simpa using ht.2)
  · have rem : (1-t) * (r+s) = s := by rw [sub_mul, one_mul, eq, add_sub_cancel_left]
    simpa only [rem, add_sub_cancel, one_smul] using
      part t (1-t) ht.1 (sub_nonneg.mpr ht.2) (by simp)

namespace BackgroundDistance
variable [MetricSpace X] {a : ComplexCover ι κ X} {b : a.Potential}

theorem oscillation_linear (base : b.BackgroundDistance) {r M : ℝ}
    (hr : 0 < r) (hm : 0 ≤ M) {v : X → ℝ}
    (h : ∀ x y, dist x y ≤ r → |v x - v y| ≤ M) (x y : X) :
    |v x - v y| ≤ (1 + dist x y / r) * M := by
  simp only [← Real.dist_eq] at h ⊢
  exact Chain.map_dist_le_of_cut step_cut base hr hm h x y

/-- The quadratic form of the scale estimate used in Tian–Zheng, p. 47. -/
theorem oscillation (base : b.BackgroundDistance) {r M : ℝ}
    (hr : 0 < r) (hm : 0 ≤ M) {v : X → ℝ}
    (h : ∀ x y, dist x y ≤ r → |v x - v y| ≤ M) (x y : X) :
    |v x - v y| ≤ 2 * (1 + dist x y ^ 2 / r ^ 2) * M := by
  refine (base.oscillation_linear hr hm h x y).trans (mul_le_mul_of_nonneg_right ?_ hm)
  rw [← div_pow]
  linarith only [sq_nonneg (dist x y / r - 1), sq_nonneg (dist x y / r)]

end BackgroundDistance
end ComplexCover.Potential
end Kahler
