module

public import Kahler.ObstacleSupport
public import Kahler.OrderedEnergy
import Mathlib.Tactic.Positivity

/-! # Two applications of the ordered energy comparison

The same continuous negative barrier controls the envelope in both
comparisons. Only the larger obstacle is used to choose its multiple.
-/
@[expose] public section
noncomputable section
namespace Kahler.InverseCapacity
open Set MeasureTheory

variable {m : ℕ} {D U V : Set (Fin m → ℂ)} {MA : (D → ℝ) → Measure D}
  {M : (U → ℝ) → Measure U} {h k ρ : D → ℝ} {H : Set D} {b t : ℝ}

theorem UpperRegularization.barrier_le
    (reg : UpperRegularization (relativeSup (boundedPSH D) H) h)
    (ch : IsCompact H) (ne : H.Nonempty)
    (p : boundedPSH D ρ) (cont : Continuous ρ) (neg : ∀ x, ρ x < 0) :
    ∃ L : ℝ, 0 < L ∧ L • ρ ≤ h := by
  obtain ⟨z,_,mx⟩ := ch.exists_isMaxOn ne cont.continuousOn
  let L := (-ρ z)⁻¹
  have pos : 0 < L := inv_pos.mpr (neg_pos.mpr (neg z))
  refine ⟨L,pos,le_trans (le_relativeSup (p.smul pos.le)
    (fun x => (mul_neg_of_pos_of_neg pos (neg x)).le) ?_) reg.major⟩
  intro x hx
  refine (mul_le_mul_of_nonneg_left (show ρ x ≤ ρ z from mx hx) pos.le).trans_eq ?_
  rw [show L = -((ρ z)⁻¹) by simp [L],neg_mul,inv_mul_cancel₀ (neg z).ne]

theorem compact_obstacle (bounded : Bornology.IsBounded U) (inc : closure U ⊆ D) :
    IsCompact (obstacleSet D U) :=
  Topology.IsInducing.subtypeVal.isCompact_preimage' bounded.isCompact_closure
    (by rw [Subtype.range_coe]; exact inc)

/-- Construct all inputs to the numerical increment. The relative
capacity bound is on the closure of V in U, while both extremals and
both energies refer to the original open set D. -/
theorem EnergyComparisonOn.obstacle
    (energy : EnergyComparisonOn D MA ρ)
    (p : boundedPSH D ρ) (cont : Continuous ρ) (neg : ∀ x, ρ x < 0)
    (hm : 0 < m) (op : IsOpen D) (ma : LocalOperator D MA)
    (ref : LocalMaximality m) (support : ExtremalSupport D MA) (gap : NegligibleGap D MA)
    (ou : IsOpen U) (bu : Bornology.IsBounded U) (ne : U.Nonempty)
    (sub : closure U ⊆ D) (inc : closure V ⊆ U)
    (mu : LocalOperator U M) (fin : relativeCapacity (psh U) M (obstacleSet U V) ≠ ⊤)
    (rh : UpperRegularization (relativeSup (boundedPSH D) (obstacleSet D U)) h)
    (rk : UpperRegularization (relativeSup (boundedPSH D) (obstacleSet D V)) k)
    (ord : h ≤ k) (hb : 0 < b) (ht : 0 < t) :
    ∃ P, Obstacle MA m h k P (obstacleSet D V) b t (obstacleCapacity U M V) := by
  have ud : U ⊆ D := subset_closure.trans sub
  have ch := compact_obstacle bu sub
  have cf := compact_obstacle (bu.subset (subset_closure.trans inc)) (inc.trans ud)
  have fit : obstacleSet D V ⊆ obstacleSet D U := preimage_mono (inc.trans subset_closure)
  have nh := (obstacle_interior ou ne sub).mono interior_subset
  obtain ⟨L,hl,le⟩ := rh.barrier_le ch nh p cont neg
  have ph := rh.bounded op
  have pk := rk.bounded op
  have nz (x) := (rh.mem (boundedPSH_const D (-1)) x).2
  obtain ⟨P,env,lower⟩ := exists_ordered_envelope op ph pk nz ord hb.le ht.le
  have pos := add_pos hb ht
  have floor : ((b+t)*L) • ρ ≤ P := by
    rw [mul_smul]
    exact le_trans (fun x => mul_le_mul_of_nonneg_left (le x) pos.le) lower
  have first := energy P _ env.1.1 (pk.smul pos.le) _ (mul_pos pos hl) floor env.1.2.2
    (fun x => mul_nonpos_of_nonneg_of_nonpos pos.le (rk.mem (boundedPSH_const D (-1)) x).2)
  have second := energy P _ env.1.1 (ph.smul hb.le) _ (mul_pos pos hl) floor env.1.2.1
    (fun x => mul_nonpos_of_nonneg_of_nonpos hb.le (nz x))
  have off := strict_gap_null hm op ma ref support gap ch cf fit rh rk hb ht env
  obtain ⟨finite,mass⟩ := rh.obstacle_mass ma mu ou ud inc ht env.1.1 lower env.1.2.1 fin
  exact ⟨P,lower,env.1.2.1,cf.measurableSet,finite,
    (second.mixed.sub second.left).aestronglyMeasurable,off,mass,first.lower,second.upper⟩

end Kahler.InverseCapacity
