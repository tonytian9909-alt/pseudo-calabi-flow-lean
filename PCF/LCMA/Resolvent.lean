module

public import Mathlib.Algebra.GroupWithZero.Action.Units
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Basic.Real.Basic

/-!
# The LCMA resolvent

Tian–Zheng, arXiv:2612.44063v1, Definitions 1.2–1.3. In the weak formulation,
`J` maps a potential into the dual space and `L` represents the linearized operator.
The algebraic identities below allow any nonzero `t`.
-/

public section

namespace PCF.LCMA

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
variable (J L : E →ₗ[ℝ] F) {t : ℝ} {u v z : E}

/-- The resolvent equation for `v` is equivalent to the error equation for `u - v`. -/
theorem resolvent_iff_error (ht : t ≠ 0) :
    J v - t • L v = J u ↔ t⁻¹ • J (u - v) - L (u - v) = -L u := by
  conv_rhs =>
    rw [map_sub, map_sub, sub_eq_iff_eq_add, ← add_sub_assoc, neg_add_cancel,
      zero_sub, inv_smul_eq_iff₀ ht, smul_neg, sub_eq_iff_eq_add']
  rw [sub_eq_add_neg, eq_comm]

/-- With uniqueness for the shifted operator, the given solution `z` equals `u - v`. -/
theorem eq_sub_of_resolvent (ht : t ≠ 0)
    (hinj : Function.Injective (fun x => t⁻¹ • J x - L x))
    (hv : J v - t • L v = J u) (hz : t⁻¹ • J z - L z = -L u) :
    z = u - v :=
  hinj (hz.trans ((resolvent_iff_error J L ht).mp hv).symm)

end PCF.LCMA
