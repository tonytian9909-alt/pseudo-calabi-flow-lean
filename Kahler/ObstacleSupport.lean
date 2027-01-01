module

public import Kahler.CompactMaximal
public import Kahler.Pluripotential.PSHPasting
public import Kahler.LocalMAConstant
public import Kahler.ObstacleDomain
public import Kahler.ObstacleComparison

/-! # The strict gap of a double envelope

Tian–Zheng, Claim 5.18. The larger obstacle may have irregular points
on its boundary. Capacity nullity is used for the measure of the
envelope, not just the measure of the relative extremal.
-/
@[expose] public section
noncomputable section
namespace Kahler.InverseCapacity
open Set MeasureTheory

variable {m : ℕ} {D : Set (Fin m → ℂ)} {MA : (D → ℝ) → Measure D}
  {H F : Set D} {h k P : D → ℝ} {b t : ℝ}

theorem LocalOperator.maximal_iff (ma : LocalOperator D MA) (op : IsOpen D)
    (ref : LocalMaximality m) (p : boundedPSH D P) (oh : IsOpen H) :
    MaximalOn (localPSH D) H P ↔ MA P H = 0 :=
  ref.iff_on op p (ma P p.1 p.2) (p.pasting op) oh

theorem UpperRegularization.scaled_maximal
    (reg : UpperRegularization (relativeSup (boundedPSH D) H) h)
    (ma : LocalOperator D MA) (op : IsOpen D)
    (ref : LocalMaximality m) (support : ExtremalSupport D MA)
    (ch : IsCompact H) (hb : 0 < b) :
    MaximalOn (localPSH D) Hᶜ (b • h) := by
  have p := reg.bounded op
  apply (ma.maximal_iff op ref (p.smul hb.le) ch.isClosed.isOpen_compl).mpr
  have test := p.1.capacityTest_add_one (reg.mem (boundedPSH_const D (-1)))
  rw [(ma.affineScaling op).smul_of_add_one test b hb, smul_apply,
    support H ch h reg p.1, smul_zero]

/-- The second mass estimate of Claim 5.18. Neither the energy nor a
reference to the smaller open domain enters this comparison. -/
theorem strict_gap_null (hm : 0 < m) (op : IsOpen D)
    (ma : LocalOperator D MA) (ref : LocalMaximality m)
    (support : ExtremalSupport D MA) (gap : NegligibleGap D MA)
    (ch : IsCompact H) (cf : IsCompact F) (sub : F ⊆ H)
    (rh : UpperRegularization (relativeSup (boundedPSH D) H) h)
    (rk : UpperRegularization (relativeSup (boundedPSH D) F) k)
    (hb : 0 < b) (ht : 0 < t)
    (env : IsGreatest {f | boundedPSH D f ∧ f ≤ b • h ∧ f ≤ (b+t) • k} P) :
    MA P ({x | P x < (b • h) x} \ F) = 0 := by
  have p : boundedPSH D P := env.1.1
  have bd := rh.mem (boundedPSH_const D (-1))
  have off := rh.scaled_maximal ma op ref support ch hb
  have outer : MaximalOn (localPSH D) (closure H)ᶜ (b • h) := by
    rwa [ch.isClosed.closure_eq]
  have maximum : MaximalOn (localPSH D) univ (fun _ => -b) := by
    apply (ma.maximal_iff op ref (boundedPSH_const D (-b)) isOpen_univ).mpr
    rw [ma.const_zero op hm,FunLike.coe_zero,Pi.zero_apply]
  have e : IsGreatest {f | localPSH D univ f ∧ f ≤ b • h ∧ f ≤ (b+t) • k} P := by
    simpa only [localPSH_univ] using env
  obtain ⟨C,bound⟩ := p.2
  have bound' (x) : |P x| ≤ |C|+1 := (bound x).trans
    ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one))
  have null := ma.mass_zero op p.1 (add_pos_of_nonneg_of_pos (abs_nonneg C) zero_lt_one)
    bound' (gap H ch h rh)
  refine envelope_off e (p.pasting op) sub hb.le (fun x => (bd x).1) outer
    (rk.scaled_maximal ma op ref support cf (add_pos hb ht)) maximum
    ((p.1.1.isOpen_preimage (-b)).sdiff cf.isClosed)
    (fun _ o => (ma.maximal_iff op ref p o).mp) null ?_
  rw [ch.isClosed.closure_eq]
  intro x hx
  exact (le_of_not_gt hx.2).antisymm (rh.major x) |>.trans
    (relativeSup_eq_neg_one (boundedPSH_const D (-1)) hx.1)

end Kahler.InverseCapacity
