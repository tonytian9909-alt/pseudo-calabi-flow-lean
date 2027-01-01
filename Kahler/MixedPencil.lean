module

public import Kahler.PencilPolynomial
public import Kahler.SegmentVariation
import Kahler.PolynomialVariation
import Kahler.PencilEndpoints

/-! # Coefficients of mixed powers and the Green recursion

The k-th coefficient includes the binomial multiplicity. Differentiating
the background inserts one test Hessian into the other n-k factors.
This normalization avoids division at the endpoints.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open Polynomial MeasureTheory Set Filter
open scoped Topology

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M] {a : ComplexCover ι κ M}
  (b u v : a.Potential) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

local notation "n" => Fintype.card ι

section
variable [Countable κ]

def testedPolynomial (f : C(M,ℝ)) : ℝ[X] :=
  (b.volumePencil_polynomial u ν f.continuous).choose

theorem testedPolynomial_degree (f : C(M,ℝ)) :
    (b.testedPolynomial u ν f).natDegree ≤ n :=
  (b.volumePencil_polynomial u ν f.continuous).choose_spec.1

theorem testedPolynomial_eval (f : C(M,ℝ)) (t : ℝ) (ht : 0 ≤ t) :
    (b.testedPolynomial u ν f).eval t = b.volumePencil u ν f t :=
  (b.volumePencil_polynomial u ν f.continuous).choose_spec.2 t ht

def mixedPower (k : ℕ) (f : C(M,ℝ)) : ℝ := (b.testedPolynomial u ν f).coeff k

theorem mixedPower_zero (f : C(M,ℝ)) :
    b.mixedPower u ν 0 f = ∫ x, f x ∂b.volume ν := by
  rw [mixedPower, coeff_zero_eq_eval_zero, b.testedPolynomial_eval u ν f 0 le_rfl]
  simp [volumePencil]

theorem mixedPower_top (f : C(M,ℝ)) :
    b.mixedPower u ν n f = ∫ x, f x ∂u.volume ν :=
  b.volumePencil_top u ν (b.testedPolynomial_degree u ν f)
    (b.testedPolynomial_eval u ν f) (u.testedPolynomial_eval b ν f)

theorem mixedPower_segment (f : C(M,ℝ)) (k : ℕ) :
    ∃ p : ℝ[X], p.natDegree ≤ n ∧ ∀ s ∈ Icc (0:ℝ) 1,
      p.eval s = (b.segment v s).mixedPower u ν k f := by
  obtain ⟨x,w,hx,coeff,_⟩ := exists_real_samples n zero_lt_one
  choose q deg ev using fun i => b.volumePencil_segment_polynomial u v ν f.continuous (hx i).1.le
  refine ⟨∑ i, C (w k i) * q i,
    natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_le _ _).trans (deg i),?_⟩
  intro s hs
  rw [eval_finsetSum, mixedPower, coeff _ ((b.segment v s).testedPolynomial_degree u ν f)]
  exact Finset.sum_congr rfl fun i _ => by
    rw [eval_mul, eval_C, ev i s hs, testedPolynomial_eval _ _ _ _ _ (hx i).1.le]

end

variable [Fintype κ] {b u v} {φ g : C(M,ℝ)}

/-- A single application of Green symmetry gives all adjacent coefficients,
with no derivative bounds on a family of approximants. -/
theorem Represents.mixedPower_deriv (rep : b.Represents u φ) (dir : b.Represents v g)
    (w : a.Partition) (k : ℕ) :
    HasDerivWithinAt (fun s => (b.segment v s).mixedPower u ν k φ)
      (((k:ℝ)+1) * b.mixedPower u ν (k+1) g - ((n:ℝ)-k)*b.mixedPower u ν k g)
      (Ici 0) 0 := by
  apply polynomial_variation (p := b.testedPolynomial u ν g)
    (q := fun s => (b.segment v s).testedPolynomial u ν φ)
    (fun s _ => (b.segment v s).testedPolynomial_degree u ν φ)
  intro t ht
  have e : b.volumePencil u ν g =ᶠ[𝓝 t] fun x => (b.testedPolynomial u ν g).eval x := by
    filter_upwards [lt_mem_nhds ht] with x hx
    exact (b.testedPolynomial_eval u ν g x hx.le).symm
  have h := rep.pencil_variation w ν dir ht
  rw [e.deriv_eq, ((b.testedPolynomial u ν g).hasDerivAt t).deriv,
    ← b.testedPolynomial_eval u ν g t ht.le] at h
  simpa only [fun s => (b.segment v s).testedPolynomial_eval u ν φ t ht.le] using h

end Kahler.ComplexCover.Potential
