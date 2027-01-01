module

public import Kahler.FormPower
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Analysis.Calculus.Deriv.Add

/-! # First variation of the top power of a two-form

Differentiate after evaluation on a fixed frame. The full exterior
algebra needs neither a norm nor a finite-dimensional model.
-/
@[expose] public section
noncomputable section
namespace Kahler
open Module ExteriorAlgebra

/-- The derivative of a scalar observation of powers in a real algebra.
Commutation is needed only for the two elements in the pencil. -/
theorem hasDerivAt_linear_power {A : Type*} [Ring A] [Algebra ℝ A]
    {x y : A} (comm : Commute y x) (L : A →ₗ[ℝ] ℝ) (m : ℕ) :
    HasDerivAt (fun t : ℝ => L ((x + t • y)^(m+1)))
      (((m+1 : ℕ) : ℝ) * L (y * x^m)) 0 := by
  induction m generalizing L with
  | zero =>
    simpa only [map_add, map_smul, smul_eq_mul, Nat.zero_add, pow_one, pow_zero, mul_one, Nat.cast_one,
      one_mul] using ((hasDerivAt_id' (0 : ℝ)).mul_const (L y)).const_add (L x)
  | succ m ih =>
    have d := (ih (L.comp (LinearMap.mulRight ℝ x))).add
      ((hasDerivAt_id' (0 : ℝ)).mul (ih (L.comp (LinearMap.mulRight ℝ y))))
    simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, zero_smul, add_zero,
      zero_mul, one_mul, mul_assoc y, ← pow_succ, ← (comm.pow_right (m+1)).eq] at d
    have eq (t : ℝ) :
        L ((x + t • y)^(m+1+1)) =
          L ((x + t • y)^(m+1) * x) + t * L ((x + t • y)^(m+1) * y) := by
      rw [pow_succ _ (m+1), mul_add, mul_smul_comm, map_add, map_smul, smul_eq_mul]
    simp_rw [eq]
    rw [Nat.cast_succ, add_mul, one_mul]
    exact d

variable {R V : Type*} [CommRing R] [AddCommGroup V]

/-- A two-form commutes with any homogeneous element. -/
theorem commute_two_form [Module R V] {k : ℕ} (η : ⋀[R]^2 V) (ω : ⋀[R]^k V) :
    Commute (η : ExteriorAlgebra R V) (ω : ExteriorAlgebra R V) := by
  have a : η.val ∈ ⋀[R]^2 V := η.property
  have b : ω.val ∈ ⋀[R]^k V := ω.property
  rw [← (Submodule.ext_iff.mp (ιMulti_span_fixedDegree R _))] at a b
  refine Submodule.span_induction₂ (p := fun x y _ _ => x * y = y * x)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ a b
  · rintro _ _ ⟨v,rfl⟩ ⟨w,rfl⟩
    have e := ιMulti_mul_ιMulti_anticomm R v w
    rw [Nat.mul_comm k, pow_mul, show (-1 : ℤˣ) ^ (2 : ℕ) = 1 by decide, one_pow, one_smul] at e
    exact e
  all_goals simp +contextual [add_mul, mul_add]

/-- One copy of η wedged with n−1 copies of ω. The value at n=0 is
zero so the first variation formula includes the constant power. -/
def mixedWedgePower [Module R V] (n : ℕ) (ω η : ⋀[R]^2 V) : ⋀[R]^(n*2) V :=
  match n with
  | 0 => 0
  | m+1 => ⟨(η : ExteriorAlgebra R V) * (ω : ExteriorAlgebra R V)^m, by
      rw [exteriorPower, Nat.mul_comm (m+1), pow_mul, pow_succ']
      exact Submodule.mul_mem_mul η.property (Submodule.pow_mem_pow _ ω.property m)⟩

theorem hasDerivAt_evaluate_wedgePower [Module ℝ V] (n : ℕ)
    (ω η : ⋀[ℝ]^2 (Dual ℝ V)) (v : Fin (n*2) → V) :
    HasDerivAt (fun t : ℝ => evaluateForm (wedgePower n (ω + t • η)) v)
      (n * evaluateForm (mixedWedgePower n ω η) v) 0 := by
  let F := (exteriorPower.pairingDual ℝ V (n*2)).flip (exteriorPower.ιMulti ℝ _ v)
  obtain ⟨L,hL⟩ := F.exists_extend
  have eq (z : ⋀[ℝ]^(n*2) (Dual ℝ V)) : evaluateForm z v = L z :=
    (LinearMap.congr_fun hL z).symm
  simp_rw [eq]
  cases n with
  | zero =>
    simp only [wedgePower, pow_zero, Nat.cast_zero, zero_mul]
    exact hasDerivAt_const _ _
  | succ m => exact hasDerivAt_linear_power (commute_two_form η ω) L m

end Kahler
