module

public import Kahler.RealInterpolation

/-! # Polynomial limits and right derivatives

A fixed degree bound turns coefficient extraction and evaluation into
finite sums at the same interior nodes. In particular the first coefficient
can pass to the limit without any uniform estimates on derivatives.
-/
@[expose] public section
namespace Kahler
open Polynomial Filter Set
open scoped Topology

/-- Pointwise convergence inside one positive interval gives convergence
of every coefficient and of the polynomial values on the entire line. -/
theorem exists_polynomial_limit {α : Type*} {l : Filter α} {n : ℕ} {δ : ℝ}
    {p : α → ℝ[X]} {F : ℝ → ℝ} (hδ : 0 < δ) (deg : ∀ i, (p i).natDegree ≤ n)
    (lim : ∀ s ∈ Ioo 0 δ, Tendsto (fun i => (p i).eval s) l (𝓝 (F s))) :
    ∃ q : ℝ[X], q.natDegree ≤ n ∧
      (∀ s : ℝ, Tendsto (fun i => (p i).eval s) l (𝓝 (q.eval s))) ∧
      ∀ k : ℕ, Tendsto (fun i => (p i).coeff k) l (𝓝 (q.coeff k)) := by
  obtain ⟨t,w,mem,coeff,interp,value⟩ := exists_real_samples n hδ
  obtain ⟨q,hq,nodes⟩ := interp (fun j => F (t j))
  have exchange (L : ℝ[X] → ℝ) (c : Fin (n+1) → ℝ)
      (rep : ∀ r : ℝ[X], r.natDegree ≤ n → L r = ∑ j, c j * r.eval (t j)) :
      Tendsto (fun i => L (p i)) l (𝓝 (L q)) := by
    rw [rep q hq, show (fun i => L (p i)) = (fun i => ∑ j, c j * (p i).eval (t j))
      from funext fun i => rep (p i) (deg i)]
    refine tendsto_finsetSum _ fun j _ => ?_
    rw [nodes]
    exact (lim _ (mem j)).const_mul _
  refine ⟨q,hq,fun s => ?_,fun k => exchange (fun r => r.coeff k) (w k)
    (fun r hr => coeff r hr k)⟩
  obtain ⟨c,rep⟩ := value s
  exact exchange (fun r => r.eval s) c rep

/-- Agreement on the segment fixes the derivative from the right at zero,
regardless of the values of the function outside this segment. -/
theorem hasDerivWithinAt_of_polynomial_segment {p : ℝ[X]} {f : ℝ → ℝ}
    (h : ∀ s ∈ Icc (0 : ℝ) 1, p.eval s = f s) :
    HasDerivWithinAt f (p.coeff 1) (Ici 0) 0 := by
  have d := p.hasDerivWithinAt 0 (Ici 0)
  rw [← coeff_zero_eq_eval_zero, coeff_derivative, Nat.cast_zero, zero_add (1 : ℝ), mul_one] at d
  refine d.congr_of_eventuallyEq_of_mem ?_ self_mem_Ici
  filter_upwards [Icc_mem_nhdsGE (zero_lt_one : (0 : ℝ) < 1)] with s hs using (h s hs).symm

/-- Pointwise limits on the segment commute with the right derivative at
zero for functions polynomial there with a common degree bound. -/
theorem hasDerivWithinAt_of_polynomial_limit {n : ℕ} {f : ℕ → ℝ → ℝ} {d : ℕ → ℝ}
    {F : ℝ → ℝ} {D : ℝ}
    (poly : ∀ i, ∃ p : ℝ[X], p.natDegree ≤ n ∧ ∀ s ∈ Icc (0 : ℝ) 1, p.eval s = f i s)
    (hd : ∀ i, HasDerivWithinAt (f i) (d i) (Ici 0) 0)
    (lim : ∀ s ∈ Icc (0 : ℝ) 1, Tendsto (fun i => f i s) atTop (𝓝 (F s)))
    (dl : Tendsto d atTop (𝓝 D)) : HasDerivWithinAt F D (Ici 0) 0 := by
  choose p deg eq using poly
  have eval (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      Tendsto (fun i => (p i).eval s) atTop (𝓝 (F s)) :=
    (lim s hs).congr fun i => (eq i s hs).symm
  obtain ⟨q,_,values,coeff⟩ := exists_polynomial_limit zero_lt_one deg
    (fun s hs => eval s (Ioo_subset_Icc_self hs))
  have first (i : ℕ) : (p i).coeff 1 = d i :=
    (uniqueDiffWithinAt_Ici 0).eq_deriv _ (hasDerivWithinAt_of_polynomial_segment (eq i)) (hd i)
  have atZero := (coeff 1).congr first
  rw [← tendsto_nhds_unique atZero dl]
  exact hasDerivWithinAt_of_polynomial_segment fun s hs =>
    tendsto_nhds_unique (values s) (eval s hs)

end Kahler
