module

public import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Order.Interval.Set.Infinite

/-! # Recovering polynomial coefficients from positive samples

The nodes can lie inside an arbitrarily small open interval, even
when the coefficient or value sought is at a boundary point. The
weights depend only on the nodes, so one choice serves all polynomials
in a family with the same degree bound.
-/
@[expose] public section
namespace Kahler
open Polynomial

theorem exists_real_samples (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (x : Fin (n+1) → ℝ) (w : ℕ → Fin (n+1) → ℝ),
      (∀ i, x i ∈ Set.Ioo 0 δ) ∧
      (∀ p : ℝ[X], p.natDegree ≤ n → ∀ k, p.coeff k = ∑ i, w k i * p.eval (x i)) ∧
      (∀ y : Fin (n+1) → ℝ, ∃ p : ℝ[X], p.natDegree ≤ n ∧ ∀ i, p.eval (x i) = y i) ∧
      (∀ t : ℝ, ∃ w' : Fin (n+1) → ℝ, ∀ p : ℝ[X], p.natDegree ≤ n →
        p.eval t = ∑ i, w' i * p.eval (x i)) := by
  let e := (Set.Ioo_infinite hδ).natEmbedding _
  let x (i : Fin (n+1)) : ℝ := (e i.val).val
  have inj : Function.Injective x :=
    fun _ _ h => Fin.ext (e.injective (Subtype.ext h))
  let s : Finset (Fin (n+1)) := Finset.univ
  have card : s.card = n+1 := by simp [s]
  have rep (p : ℝ[X]) (hp : p.natDegree ≤ n) :
      p = Lagrange.interpolate s x (fun i => p.eval (x i)) := by
    apply Lagrange.eq_interpolate inj.injOn
    apply degree_le_natDegree.trans_lt
    rw [card, Nat.cast_withBot, Nat.cast_withBot, WithBot.coe_lt_coe]
    exact Nat.lt_succ_of_le hp
  refine ⟨x, fun k i => (Lagrange.basis s x i).coeff k, fun i => (e i.val).property,
    ?_, ?_, ?_⟩
  · intro p hp k
    conv_lhs => rw [rep p hp, Lagrange.interpolate_apply, finsetSum_coeff]
    exact Finset.sum_congr rfl fun i _ => by rw [coeff_C_mul, mul_comm]
  · intro y
    refine ⟨Lagrange.interpolate s x y, natDegree_le_iff_degree_le.mpr ?_,
      fun i => Lagrange.eval_interpolate_at_node y inj.injOn (Finset.mem_univ i)⟩
    simpa only [card, Nat.add_sub_cancel] using Lagrange.degree_interpolate_le (s := s) y inj.injOn
  · intro t
    refine ⟨fun i => (Lagrange.basis s x i).eval t, fun p hp => ?_⟩
    conv_lhs => rw [rep p hp, Lagrange.interpolate_apply, eval_finsetSum]
    exact Finset.sum_congr rfl fun i _ => by rw [eval_mul, eval_C, mul_comm]

end Kahler
