module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # Finite real spectral projections

The pointwise estimates in Tian–Zheng (5.37)–(5.38) use only finite
sums. Orthonormality enters when composing two kernels. All functions
are actual representatives, so the reproducing formula holds at every
pair of points, without a volume normalization or a completeness assumption.
-/
@[expose] public section
noncomputable section
namespace Kahler.HeatSpectral
open MeasureTheory Finset

variable {ι X : Type*} (s : Finset ι) (e : ι → X → ℝ)

def diagonal (x : X) : ℝ := ∑ i ∈ s, (e i x)^2

def kernel (x z : X) : ℝ := ∑ i ∈ s, e i x * e i z

def multiplier (L : ι → ℝ) (x z : X) : ℝ := ∑ i ∈ s, L i * (e i x * e i z)

theorem diagonal_nonneg (x : X) : 0 ≤ diagonal s e x :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem kernel_self (x : X) : kernel s e x x = diagonal s e x := by
  simp only [kernel, diagonal, sq]

theorem kernel_sq_le (x z : X) :
    |kernel s e x z|^2 ≤ diagonal s e x * diagonal s e z := by
  rw [sq_abs]
  exact sum_mul_sq_le_sq_mul_sq s (fun i => e i x) (fun i => e i z)

/-- The same diagonal controls all signed multipliers of size at most
one after rescaling. -/
theorem multiplier_sq_le_of_abs (L : ι → ℝ) {r : ℝ}
    (cap : ∀ i ∈ s, |r * L i| ≤ 1) (x z : X) :
    (r * |multiplier s e L x z|)^2 ≤ diagonal s e x * diagonal s e z := by
  rw [mul_pow, sq_abs, ← mul_pow, multiplier, mul_sum, diagonal, diagonal]
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul s
    (fun _ _ => sq_nonneg _) (fun _ _ => sq_nonneg _) ?_
  intro i hi
  rw [← mul_assoc, mul_pow, ← mul_pow (e i x) (e i z)]
  apply mul_le_of_le_one_left (sq_nonneg _)
  simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (cap i hi) 2

/-- A cutoff at frequency 1/r includes the zero modes and the endpoint. -/
theorem multiplier_sq_le (L : ι → ℝ) {r : ℝ} (hr : 0 < r)
    (hl : ∀ i ∈ s, 0 ≤ L i) (hu : ∀ i ∈ s, L i ≤ 1 / r) (x z : X) :
    (r * |multiplier s e L x z|)^2 ≤ diagonal s e x * diagonal s e z := by
  refine multiplier_sq_le_of_abs s e L (fun i hi => ?_) x z
  rw [abs_of_nonneg (mul_nonneg hr.le (hl i hi)), mul_comm]
  exact (le_div_iff₀ hr).mp (hu i hi)

variable [MeasurableSpace X] {μ : Measure X} (mem : ∀ i ∈ s, MemLp (e i) 2 μ)
include mem

theorem kernel_memLp (x : X) : MemLp (kernel s e x) 2 μ :=
  memLp_finsetSum s (f := fun i z => e i x * e i z)
    (fun i hi => (mem i hi).const_mul _)

/-- Pairing the kernel against an arbitrary L² function computes its
finite expansion in the selected family. -/
theorem kernel_mul_integral (x : X) {f : X → ℝ} (hf : MemLp f 2 μ) :
    (∫ z, kernel s e x z * f z ∂μ) = ∑ i ∈ s, e i x * ∫ z, e i z * f z ∂μ := by
  simp_rw [kernel, sum_mul, mul_assoc]
  rw [integral_finsetSum s (f := fun i z => e i x * (e i z * f z))
    (fun i hi => ((mem i hi).integrable_mul hf).const_mul _)]
  simp_rw [integral_const_mul]

variable [DecidableEq ι] (ortho : ∀ i ∈ s, ∀ j ∈ s,
  (∫ z, e i z * e j z ∂μ) = if i = j then 1 else 0)
include ortho

theorem kernel_reproduces (x : X) {j : ι} (hj : j ∈ s) :
    (∫ z, kernel s e x z * e j z ∂μ) = e j x := by
  rw [kernel_mul_integral s e mem x (mem j hj), sum_eq_single_of_mem j hj]
  · rw [ortho j hj j hj, ite_eq_left rfl, mul_one]
  · intro i hi ne
    rw [ortho i hi j hj, ite_eq_right ne, mul_zero]

theorem kernel_product_integral (x y : X) :
    (∫ z, kernel s e x z * kernel s e y z ∂μ) = kernel s e x y := by
  rw [kernel_mul_integral s e mem x (kernel_memLp s e mem y)]
  refine sum_congr rfl fun i hi => ?_
  simp_rw [mul_comm (e i _) (kernel s e y _), kernel_reproduces s e mem ortho y hi]

theorem kernel_sq_integral (x : X) :
    (∫ z, (kernel s e x z)^2 ∂μ) = diagonal s e x := by
  simp_rw [sq, kernel_product_integral s e mem ortho, kernel_self]

end Kahler.HeatSpectral
