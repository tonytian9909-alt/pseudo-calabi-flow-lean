module

public import Kahler.ExteriorPairs
public import Mathlib.LinearAlgebra.ExteriorPower.Pairing
public import Mathlib.LinearAlgebra.Determinant

/-! # Evaluation of the top exterior power in an ordered frame -/
@[expose] public section
noncomputable section
namespace Kahler
open Module ExteriorAlgebra

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {n : ℕ}

/-- The actual product in the exterior algebra belongs to degree n times the degree. -/
def wedgePower {k : ℕ} (n : ℕ) (ω : ⋀[R]^k V) : ⋀[R]^(n*k) V :=
  ⟨(ω : ExteriorAlgebra R V)^n, by
    rw [exteriorPower, Nat.mul_comm, pow_mul]
    exact Submodule.pow_mem_pow _ ω.property n⟩

/-- Pair a differential form with the ordered list of tangent vectors. -/
def evaluateForm {k : ℕ} (ω : ⋀[R]^k (Dual R V)) (v : Fin k → V) : R :=
  exteriorPower.pairingDual R V k ω (exteriorPower.ιMulti R k v)

/-- Sum of the wedges of an ordered family of pairs. -/
def pairedForm (p : Fin n → Fin 2 → V) : ⋀[R]^2 V :=
  ∑ i, exteriorPower.ιMulti R 2 (p i)

theorem pairedForm_power (c : R) (p : Fin n → Fin 2 → V) :
    wedgePower n (c • pairedForm p) =
      c^n • n.factorial • exteriorPower.ιMulti R (n*2)
        (fun k => Function.uncurry p (finProdFinEquiv.symm k)) := by
  apply Subtype.ext
  change (c • (↑(pairedForm (R := R) p) : ExteriorAlgebra R V))^n =
    c^n • n.factorial • ιMulti R (n*2) _
  rw [smul_pow, pairedForm, Submodule.coe_sum]
  simp only [exteriorPower.ιMulti_apply_coe, exterior_pair_power, exterior_blocks]

/-- Read off the top coefficient after pulling a paired form back by L.
The reindexing keeps the two members of each pair adjacent. -/
theorem evaluate_paired_power (c : R) (b : Basis (Fin (n*2)) R V) (L : V →ₗ[R] V) :
    evaluateForm (wedgePower n (c • pairedForm (fun i j =>
        (b.coord (finProdFinEquiv (i,j))).comp L))) b =
      c^n * (n.factorial : R) * L.det := by
  rw [pairedForm_power, evaluateForm, map_smul, map_nsmul, LinearMap.smul_apply,
    LinearMap.smul_apply, exteriorPower.pairingDual_ιMulti_ιMulti]
  simp only [Function.uncurry, Prod.mk.eta, Equiv.apply_symm_apply, LinearMap.comp_apply,
    smul_eq_mul, nsmul_eq_mul, mul_assoc]
  congr 2
  rw [← LinearMap.det_toMatrix b L, ← Matrix.det_transpose]
  congr 1
  ext i j
  rw [LinearMap.toMatrix_apply]
  rfl

theorem evaluate_paired (c : R) (p : Fin n → Fin 2 → Dual R V) (v w : V) :
    evaluateForm (c • pairedForm p) ![v,w] =
      c * ∑ i, (p i 0 v * p i 1 w - p i 0 w * p i 1 v) := by
  rw [evaluateForm, pairedForm, map_smul, map_sum, LinearMap.smul_apply,
    smul_eq_mul, LinearMap.sum_apply]
  refine congrArg (c * ·) (Finset.sum_congr rfl (fun i _ => ?_))
  rw [exteriorPower.pairingDual_ιMulti_ιMulti, Matrix.det_fin_two]
  simp [mul_comm]

end Kahler
