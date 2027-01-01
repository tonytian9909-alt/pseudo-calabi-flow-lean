module

public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.List.OfFn

/-! # The factorial in the top power of a sum of simple two-forms

Commute the pairs, retaining the order of the two covectors in each
pair. Neither a choice of orientation nor division by n! is needed.
-/
@[expose] public section
namespace Kahler
open ExteriorAlgebra

section
variable {A : Type*} [Semiring A]

theorem add_pow_of_square_zero {x y : A} (comm : Commute x y) (sq : x * x = 0) (m : ℕ) :
    (x+y)^(m+1) = y^(m+1) + (m+1) • (x*y^m) := by
  induction m with
  | zero => simp [add_comm]
  | succ m ih =>
    have eq : (x+y) * (x*y^m) = x*y^(m+1) := by
      rw [← mul_assoc, add_mul, sq, zero_add, ← comm.eq, mul_assoc, ← pow_succ']
    rw [pow_succ' (x+y) (m+1), ih, mul_add, mul_smul_comm, eq, add_mul,
      ← pow_succ' y (m+1), succ_nsmul _ (m+1)]
    ac_rfl

/-- Both the top power and the vanishing of the next one are useful
when expanding a form along a direct sum of coordinate planes. -/
theorem sum_pow_of_square_zero {n : ℕ} (a : Fin n → A)
    (comm : ∀ i j, Commute (a i) (a j)) (sq : ∀ i, a i * a i = 0) :
    (∑ i, a i)^n = n.factorial • (List.ofFn a).prod ∧ (∑ i, a i)^(n+1) = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    let b (i : Fin n) := a i.succ
    obtain ⟨top,vanish⟩ := ih b (fun i j => comm _ _) (fun i => sq _)
    have h := Commute.sum_right Finset.univ b (a 0) (fun _ _ => comm _ _)
    rw [Fin.sum_univ_succ, List.ofFn_succ, List.prod_cons]
    change (a 0 + ∑ i, b i)^(n+1) = _ ∧ (a 0 + ∑ i, b i)^(n+1+1) = _
    rw [add_pow_of_square_zero h (sq 0) n, add_pow_of_square_zero h (sq 0) (n+1),
      pow_succ _ (n+1), vanish, top, zero_add, mul_smul_comm, ← mul_smul, Nat.factorial_succ]
    simp [b]

end

theorem exterior_pair_power (R : Type*) [CommRing R] {V : Type*} [AddCommGroup V]
    [Module R V] {n : ℕ} (p : Fin n → Fin 2 → V) :
    (∑ i, ιMulti R 2 (p i))^n = n.factorial • (List.ofFn (fun i => ιMulti R 2 (p i))).prod := by
  refine (sum_pow_of_square_zero _ ?_ ?_).1
  · intro i j
    have e := ιMulti_mul_ιMulti_anticomm R (p i) (p j)
    rw [show (-1 : ℤˣ) ^ (2*2 : ℕ) = 1 by decide, one_smul] at e
    exact e
  · intro i
    have e := ι_mul_prod_list (R := R) (p i) (1 : Fin 2)
    rw [← ιMulti_apply] at e
    rw [ιMulti_succ_apply, ιMulti_succ_apply (Matrix.vecTail (p i)), ιMulti_zero_apply,
      mul_one] at e ⊢
    rw [mul_assoc]
    exact (congrArg (ι R (p i 0) * ·) e).trans (mul_zero _)

/-- Flatten ordered blocks without a permutation of the covectors. -/
theorem exterior_blocks (R : Type*) [CommRing R] {V : Type*} [AddCommGroup V]
    [Module R V] {m n : ℕ} (p : Fin m → Fin n → V) :
    (List.ofFn (fun i => ιMulti R n (p i))).prod =
      ιMulti R (m*n) (fun k => Function.uncurry p (finProdFinEquiv.symm k)) := by
  simp only [ιMulti_apply]
  rw [List.ofFn_mul (m := m) (n := n),List.prod_flatten,List.map_ofFn]
  have h (i : Fin m) (j : Fin n) (hij : i.val * n + j.val < m * n) :
      finProdFinEquiv.symm (⟨i.val * n + j.val,hij⟩ : Fin (m*n)) = (i,j) := by
    apply finProdFinEquiv.injective
    rw [Equiv.apply_symm_apply]
    exact Fin.ext (by simp [Nat.add_comm, Nat.mul_comm])
  simp only [Function.comp_def, h, Function.uncurry]

end Kahler
