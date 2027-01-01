module

public import Kahler.NestedExtremals
public import Kahler.LogCapacityScale
public import Kahler.PolydiscVolume
public import Kahler.MixedGradient
import Kahler.LogMassTest
import Kahler.CapacityDensityFloor
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # A logarithmic lower bound for relative capacity

Tian–Zheng, proof of Lemma 5.13 after (5.34). A smooth logarithmic
test suffices instead of an exact capacity formula for concentric
balls. The ambient domain need not be a polydisc. The test region
is a closed polydisc in the sup norm.
-/
@[expose] public section
noncomputable section
namespace Kahler.InverseCapacity
open MixedGradient Set MeasureTheory Metric

variable {m : ℕ} {D : Set (Fin m → ℂ)} {MA : (D → ℝ) → Measure D}
  {q : Fin m → ℂ} {t : ℝ} {V : Set (Fin m → ℂ)}

def logMassConstant (m : ℕ) : ℝ :=
  ((m.factorial:ℝ)*2^m / ((m:ℝ)+1)^(m+1)) * polydiscVolume m

theorem logMassConstant_pos (m : ℕ) : 0 < logMassConstant m := by
  unfold logMassConstant
  exact mul_pos (by positivity) (polydiscVolume_pos m)

theorem LocalOperator.log_lower (ma : LocalOperator D MA) (hm : 0 < m)
    (op : IsOpen D) (size : ∀ x ∈ D, mass (x-q) ≤ (m:ℝ)*16)
    (ht : 0 < t) (inc : closedBall q t ⊆ V) (sub : closure V ⊆ D) :
    ENNReal.ofReal (logMassConstant m / Real.log (1 + (m:ℝ)*16/t^2)^m) ≤
      relativeCapacity (psh D) MA (obstacleSet D V) := by
  obtain ⟨f,sm,p,bd,floor⟩ := exists_logMassTest_on hm q ht size
  have inside := inc.trans subset_closure
  have bound := ma.density_floor op sm p bd (inside.trans sub)
    (preimage_mono inside) floor
  have log : 0 < Real.log (1 + (m:ℝ)*16/t^2) :=
    Real.log_pos (lt_add_of_pos_right _ (by positivity))
  refine le_trans (le_of_eq ?_) bound
  rw [← ofReal_measureReal (μ := volume) (s := closedBall q t)
    measure_closedBall_lt_top.ne,← ENNReal.ofReal_mul (by positivity),volume_closedPolydisc q ht]
  unfold logMassConstant
  congr 1
  field_simp

/-- The coefficient is fixed before the domain, center, measure,
and terminal scale. Finiteness follows from the ambient extremal. -/
theorem terminal_radius {α r k s : ℝ} (hm : 0 < m) (ha : 0 < α) (ha₁ : α < 1) (hr : 0 < r)
    (hk : 0 < k) (hs : 0 < s) :
    ∃ L : ℝ, 0 < L ∧ ∀ (q : Fin m → ℂ) (D : Set (Fin m → ℂ)), IsOpen D →
      (∀ x ∈ D, mass (x-q) ≤ (m:ℝ)*16) → ∀ MA, LocalOperator D MA →
      ∀ (j : ℕ), 1 ≤ j → ∀ V : Set (Fin m → ℂ),
        closedBall q (k * (α^j * r)^s) ⊆ V → closure V ⊆ D →
        relativeCapacity (psh D) MA (obstacleSet D V) ≠ ⊤ →
        radius m (obstacleCapacity D MA V) ≤ L * j := by
  obtain ⟨L,hL,scale⟩ := log_capacity_scale hm ha ha₁ hr hk hs (logMassConstant_pos m)
    (show 0 < (m:ℝ)*16 by positivity)
  refine ⟨L,hL,?_⟩
  intro q D op size MA ma j hj V inc sub fin
  exact scale j hj _ ((ENNReal.ofReal_le_iff_le_toReal fin).mp
    (ma.log_lower hm op size (by positivity) inc sub))

end Kahler.InverseCapacity
