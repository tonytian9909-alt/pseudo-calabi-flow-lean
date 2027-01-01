module

public import Kahler.VolumePencil
public import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Endpoint coefficients of tested Kähler volumes

Swapping the two endpoints reflects the polynomial at the dimension,
even when cancellations lower its actual degree.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MeasureTheory Polynomial Set

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  [Countable κ] [MeasurableSpace M] [BorelSpace M] {a : ComplexCover ι κ M}
  (b u : a.Potential) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
  {f : M → ℝ} {p q : ℝ[X]}

theorem volumePencil_inv {x : ℝ} (hx : 0 < x) :
    b.volumePencil u ν f x = u.volumePencil b ν f x⁻¹ * x ^ Fintype.card ι := by
  have hr : x / (1+x) ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg hx.le (by positivity), (div_le_one (by positivity)).mpr (le_add_of_nonneg_left zero_le_one)⟩
  have hs : x⁻¹ / (1+x⁻¹) = 1 - x / (1+x) := by field_simp; ring
  have ht : 1 - x / (1+x) ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hr.2, sub_le_self _ hr.1⟩
  have swap : b.segment u (x / (1+x)) = u.segment b (1 - x / (1+x)) := by
    apply eq_of_v
    funext i y
    rw [segment_v _ _ hr, segment_v _ _ ht]
    ring
  rw [volumePencil, volumePencil, hs, swap, mul_right_comm, ← mul_pow,
    add_mul, one_mul, inv_mul_cancel₀ hx.ne', add_comm x]

theorem volumePencil_reflect (dp : p.natDegree ≤ Fintype.card ι)
    (ep : ∀ t : ℝ, 0 ≤ t → p.eval t = b.volumePencil u ν f t)
    (eq : ∀ t : ℝ, 0 ≤ t → q.eval t = u.volumePencil b ν f t) :
    reflect (Fintype.card ι) p = q := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.Ioi_infinite (0:ℝ)).mono ?_
  intro x hx
  have pos : 0 < x := hx
  let := invertibleOfNonzero (inv_pos.mpr pos).ne'
  have h := eval₂_reflect_mul_pow (RingHom.id ℝ) x⁻¹ _ p dp
  rw [eval₂_id, eval₂_id, invOf_eq_inv, inv_inv, ep _ (inv_pos.mpr pos).le,
    b.volumePencil_inv u ν (inv_pos.mpr pos), inv_inv, ← eq x pos.le] at h
  exact mul_right_cancel₀ (pow_ne_zero _ (inv_pos.mpr pos).ne') h

/-- No regularity or sign assumption on the test function is needed
once both orientations of the pencil admit polynomial representations. -/
theorem volumePencil_top (dp : p.natDegree ≤ Fintype.card ι)
    (ep : ∀ t : ℝ, 0 ≤ t → p.eval t = b.volumePencil u ν f t)
    (eq : ∀ t : ℝ, 0 ≤ t → q.eval t = u.volumePencil b ν f t) :
    p.coeff (Fintype.card ι) = ∫ x, f x ∂u.volume ν := by
  have h := congrArg (fun r : ℝ[X] => r.coeff 0) (b.volumePencil_reflect u ν dp ep eq)
  rw [coeff_reflect, revAt_zero, coeff_zero_eq_eval_zero, eq 0 le_rfl] at h
  simpa only [volumePencil, zero_div, segment_zero, add_zero, one_pow, one_mul] using h

end Kahler.ComplexCover.Potential
