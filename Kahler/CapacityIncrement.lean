module

public import Kahler.ExtremalEnergy
public import Kahler.Pluripotential.ContactMassLoss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The capacity increment from two obstacle comparisons

The operator acts on a fixed ambient domain. The relative capacity c
is computed in a smaller domain, while the two extremal masses are
computed in the ambient one. No relation between these three numbers
is assumed. See Tian–Zheng, §5.4.1, Step 5.
-/
@[expose] public section
noncomputable section
namespace Kahler.InverseCapacity
open MeasureTheory Set

variable {X : Type*} [MeasurableSpace X] {MA : (X → ℝ) → Measure X}
  {N : ℕ} {E D c b t : ℝ} {h k P : X → ℝ} {F : Set X}

/-- Height chosen so that (N+1) t^N c = 1. -/
def height (N : ℕ) (c : ℝ) := radius N (((N:ℝ) + 1) * c)

theorem height_pos (N : ℕ) (hc : 0 < c) : 0 < height N c :=
  radius_pos _ (by positivity)

theorem height_normalized (hN : 0 < N) (hc : 0 < c) :
    ((N:ℝ)+1) * (height N c ^ N * c) = 1 := by
  rw [mul_left_comm]
  exact normalized hN (by positivity : 0 < ((N:ℝ)+1)*c)

/-- The envelope is between (b+t)h and bh. Its Monge–Ampère measure
charges the strict gap only on F. The two energy comparisons are the
separate applications of Claim 5.17, not assumed capacity comparisons. -/
structure Obstacle (MA : (X → ℝ) → Measure X) (N : ℕ) (h k P : X → ℝ)
    (F : Set X) (b t c : ℝ) : Prop where
  lower : (b+t) • h ≤ P
  upper : P ≤ b • h
  measurable : MeasurableSet F
  finite : MA P F ≠ ⊤
  gap : AEStronglyMeasurable (fun x => (b • h) x - P x) (MA P)
  outside : MA P ({x | P x < (b • h) x} \ F) = 0
  mass : (MA P).real F ≤ t ^ N * c
  first : energy MA ((b+t) • k) ≤ energy MA P
  second : energy MA P - energy MA (b • h) ≤
    ((N:ℝ)+1) * ∫ x, (b • h) x - P x ∂MA P

theorem Obstacle.cost (o : Obstacle MA N h k P F b t c)
    (low : ∀ x, -1 ≤ h x) (ht : 0 < t) (unit : ((N:ℝ)+1) * (t ^ N * c) = 1) :
    energy MA P - energy MA (b • h) ≤ t := by
  have gap (x : X) : (b • h) x - P x ≤ t := by
    have l := o.lower x
    simp only [Pi.smul_apply, smul_eq_mul, add_mul] at l ⊢
    linarith only [l,mul_le_mul_of_nonneg_left (low x) ht.le]
  obtain ⟨_,eq,le⟩ := contact_mass_loss_of_nonneg (MA P) o.finite o.measurable
    o.gap o.upper gap o.outside
  apply o.second.trans
  refine (mul_le_mul_of_nonneg_left
    ((eq.trans_le le).trans (mul_le_mul_of_nonneg_left o.mass ht.le)) (by positivity)).trans_eq ?_
  rw [mul_left_comm, unit, mul_one]

/-- The normalized energy inequality first yields a bound on the
next ambient mass. Taking a positive root then gives the increment. -/
theorem increment (hN : 0 < N) (hc : 0 < c)
    (e : Extremal MA N h E) (d : Extremal MA N k D)
    (o : Obstacle MA N h k P F (radius N E) (height N c) c) :
    radius N E + height N c ≤ radius N D := by
  have ht := height_pos N hc
  have pos := add_pos (radius_pos N e.pos) ht
  have cost := o.cost e.lower ht (height_normalized hN hc)
  rw [e.normalized_energy hN] at cost
  apply le_radius hN d.pos pos
  rw [← d.scaled_energy pos]
  exact o.first.trans (sub_le_iff_le_add'.mp cost)

end Kahler.InverseCapacity
