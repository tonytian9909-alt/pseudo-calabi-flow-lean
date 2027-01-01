module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Mixed cofactor estimates at the identity

The contraction convention is uᵢ Cⱼᵢ conj(fⱼ). A rank-one insertion
produces the orthogonal projection times |p|², including at p = 0.
For a general insertion keep explicit track of the dimension in the
trace estimate. Neither bound requires a nonzero gradient.
-/
@[expose] public section
noncomputable section
namespace Kahler.MixedGradient
open scoped ComplexConjugate

variable {ι : Type*} [Fintype ι]

def mass (u : ι → ℂ) : ℝ := ∑ i, ‖u i‖^2

def energy (H : Matrix ι ι ℂ) : ℝ := ∑ j, mass (H j)

def pair (C : Matrix ι ι ℂ) (u f : ι → ℂ) : ℝ :=
  (∑ j, ∑ i, u i * (C j i * conj (f j))).re

def tensor (p : ι → ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun j i => p j * conj (p i)

theorem mass_nonneg (u : ι → ℂ) : 0 ≤ mass u :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem energy_nonneg (H : Matrix ι ι ℂ) : 0 ≤ energy H :=
  Finset.sum_nonneg fun _ _ => mass_nonneg _

private theorem sum_mul_sq (u v : ι → ℂ) :
    ‖∑ i, u i * v i‖^2 ≤ mass u * mass v := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

private theorem sum_pair_sq (u f : ι → ℂ) :
    (∑ j, u j * conj (f j)).re ^ 2 ≤ mass u * mass f := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
    |>.trans (sum_mul_sq u (fun j => conj (f j)))
  simpa only [sq_abs, mass, Complex.norm_conj] using h

theorem pair_sq (C : Matrix ι ι ℂ) (u f : ι → ℂ) :
    pair C u f ^ 2 ≤ energy C * mass u * mass f := by
  unfold pair
  simp only [← mul_assoc, ← Finset.sum_mul]
  refine (sum_pair_sq _ _).trans (mul_le_mul_of_nonneg_right ?_ (mass_nonneg _))
  unfold energy
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => (sum_mul_sq u (C i)).trans_eq (mul_comm _ _)

theorem trace_tensor (p : ι → ℂ) : (tensor p).trace = (mass p : ℂ) := by
  simp only [tensor, Matrix.trace, Matrix.diag_apply, Matrix.of_apply, Complex.mul_conj',
    mass, Complex.ofReal_sum, Complex.ofReal_pow]

private def orthogonal (p u : ι → ℂ) (j : ι) :=
  (mass p : ℂ) * u j - (∑ i, u i * conj (p i)) * p j

private theorem mass_orthogonal (p u : ι → ℂ) :
    mass (orthogonal p u) = mass p ^ 2 * mass u -
      mass p * ‖∑ i, u i * conj (p i)‖^2 := by
  let a := ∑ i, u i * conj (p i)
  have cancel : ∑ j, orthogonal p u j * conj (p j) = 0 := by
    simp only [orthogonal, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [show ∑ j, p j * conj (p j) = (mass p : ℂ) from trace_tensor p, mul_comm, sub_self]
  have paired : ∑ j, orthogonal p u j * conj (u j) =
      (mass p : ℂ) * (mass u : ℂ) - a * conj a := by
    simp only [orthogonal, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [show ∑ j, u j * conj (u j) = (mass u : ℂ) from trace_tensor u]
    simp only [a, map_sum, map_mul, starRingEnd_self_apply]
    congr 2
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  apply Complex.ofReal_injective
  rw [← trace_tensor, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj']
  change (∑ j, orthogonal p u j * conj (orthogonal p u j)) =
    (mass p : ℂ)^2 * (mass u : ℂ) - (mass p : ℂ) * (a * conj a)
  have eq (j : ι) : conj (orthogonal p u j) =
      (mass p : ℂ) * conj (u j) - conj a * conj (p j) := by
    simp only [orthogonal, a, map_sub, map_mul, Complex.conj_ofReal]
  simp only [eq, mul_sub, mul_left_comm (orthogonal p u _), Finset.sum_sub_distrib,
    ← Finset.mul_sum, cancel, paired]
  ring

theorem trace_sq (H : Matrix ι ι ℂ) :
    ‖H.trace‖ ^ 2 ≤ Fintype.card ι * energy H := by
  have h := sum_mul_sq (fun _ : ι => (1 : ℂ)) (fun j => H j j)
  simp only [one_mul, mass, norm_one, one_pow, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  exact Finset.sum_le_sum fun j _ => Finset.single_le_sum (f := fun i => ‖H j i‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)

variable [DecidableEq ι]

def mixed (H : Matrix ι ι ℂ) : Matrix ι ι ℂ := H.trace • (1 : Matrix ι ι ℂ) - H

private theorem pair_tensor (p u f : ι → ℂ) :
    pair (mixed (tensor p)) u f = (∑ j, orthogonal p u j * conj (f j)).re := by
  unfold pair
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [mixed, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    trace_tensor, sub_mul, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, mul_one,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, orthogonal]
  simp only [tensor, Matrix.of_apply, Finset.sum_mul]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun _ _ => by ring

/-- Exact cancellation when the differentiated function is P itself. -/
theorem pair_self (p f : ι → ℂ) : pair (mixed (tensor p)) p f = 0 := by
  rw [pair_tensor]
  simp only [orthogonal, show ∑ i, p i * conj (p i) = (mass p : ℂ) from trace_tensor p,
    sub_self, zero_mul, Finset.sum_const_zero, Complex.zero_re]

theorem pair_sub (p a f : ι → ℂ) :
    pair (mixed (tensor p)) (p-a) f = -pair (mixed (tensor p)) a f := by
  have h := pair_self p f
  unfold pair at *
  simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Complex.sub_re, h, zero_sub]

theorem pair_tensor_sq (p u f : ι → ℂ) :
    pair (mixed (tensor p)) u f ^ 2 ≤ mass p ^ 2 * mass u * mass f := by
  rw [pair_tensor]
  refine (sum_pair_sq _ _).trans (mul_le_mul_of_nonneg_right ?_ (mass_nonneg _))
  rw [mass_orthogonal]
  exact sub_le_self _ (mul_nonneg (mass_nonneg _) (sq_nonneg _))

/-- The trace part can cost √n. Estimating its full matrix norm
instead would incur another factor of √n. -/
theorem pair_mixed_sq (H : Matrix ι ι ℂ) (p f : ι → ℂ) :
    pair (mixed H) p f ^ 2 ≤ 2 * ((Fintype.card ι : ℝ)+1) * energy H * mass p * mass f := by
  let z := H.trace * (∑ i, p i * conj (f i))
  have hz : pair (mixed H) p f = z.re - pair H p f := by
    unfold pair mixed
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      sub_mul, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, mul_one,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Complex.sub_re]
    congr 2
    unfold z
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hz' : z.re ^ 2 ≤ Fintype.card ι * energy H * (mass p * mass f) := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm z) 2
    rw [sq_abs] at h
    apply h.trans
    rw [show z = _ from rfl, norm_mul, mul_pow]
    have hpf := sum_mul_sq p (fun i => conj (f i))
    simp only [mass, Complex.norm_conj] at hpf
    exact mul_le_mul (trace_sq H) hpf (sq_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) (energy_nonneg _))
  rw [hz]
  linarith only [hz', pair_sq H p f, sq_nonneg (z.re + pair H p f)]

end Kahler.MixedGradient
