module

public import Kahler.Pluripotential.PenaltyBounds
public import Kahler.Pluripotential.ContactForm
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! # Log density bounds for an approximate penalty equation

The reference metric for the density may differ from the background
of the obstacle. Both determinants are divided by the same density
at a minimum of the gap.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open Set
open scoped ComplexOrder

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} {b u v : a.Potential} {f ψ : M → ℝ}

/-- At a local minimum of the gap the obstacle form dominates the
represented metric. The density comparison holds in any reference metric. -/
theorem Represents.detRatio_at_min (rep : b.Represents u ψ) (hf : a.Twice f)
    (v : a.Potential) {z : M} (hm : IsLocalMin (fun y => f y - ψ y) z) :
    (a.testForm b.metric f (a.index z) (a.point z)).PosDef ∧
      Real.exp (v.ratio u z) ≤ v.detRatio (a.testForm b.metric f) z := by
  have hy := a.point_mem z
  have cmp := hf.hessian_compare_at_min rep.twice hy (by rwa [point_eq])
  have diff : (a.testForm b.metric f (a.index z) (a.point z) -
      u.metric (a.index z) (a.point z)).PosSemidef := by
    rw [hessian,hessian,rep.gram hy] at cmp
    rw [testForm]
    convert cmp using 1
    abel
  have pos : (u.metric (a.index z) (a.point z)).PosDef := u.positive _ _ hy
  constructor
  · simpa only [add_comm _ (_ - _), sub_add_cancel] using pos.add_posSemidef diff
  have det := Contact.det_lower_of_sub_posSemidef (d := 1)
    (H := a.testForm b.metric f (a.index z) (a.point z)) zero_lt_one pos
    (by simpa only [Complex.ofReal_one,one_smul] using diff)
  rw [one_pow,one_mul] at det
  have eq := v.exp_ratio u hy
  rw [point_eq] at eq
  rw [eq,detRatio]
  exact div_le_div_of_nonneg_right det (v.density_pos _ _ hy).le

/-- A bound on the semipositive locus suffices. The two errors come
from evaluating the equation at the minimum and at the requested point. -/
theorem penalty_ratio_bound [CompactSpace M] {C β ε : ℝ}
    (hf : a.Twice f) (rep : b.Represents u ψ) (hC : 0 < C) (hβ : 0 < β)
    (cap : ∀ x, (a.testForm b.metric f (a.index x) (a.point x)).PosSemidef →
      v.detRatio (a.testForm b.metric f) x ≤ C)
    (err : ∀ x, |v.ratio u x - β * (ψ x - f x)| ≤ ε) (x : M) :
    v.ratio u x ≤ Real.log C + 2 * ε := by
  have cont : Continuous (fun y => f y - ψ y) :=
    (a.continuous_test hf).sub (a.continuous_test rep.twice)
  obtain ⟨z,_,hm⟩ := isCompact_univ.exists_isMinOn ⟨x,mem_univ _⟩ cont.continuousOn
  obtain ⟨pos,det⟩ := rep.detRatio_at_min hf v (hm.isLocalMin (by simp))
  have bound := (Real.le_log_iff_exp_le hC).mpr (det.trans (cap z pos.posSemidef))
  have gap : f z - ψ z ≤ f x - ψ x := hm (mem_univ x)
  linarith only [bound, mul_le_mul_of_nonneg_left gap hβ.le,
    (abs_le.mp (err z)).1, (abs_le.mp (err x)).2]

end Kahler.ComplexCover.Potential
