module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Real.Sqrt
import Kahler.IntegralGram

/-! # Continuity of a Poisson energy from a continuous residual

The solutions need only be continuous in space at each parameter.
A uniform second moment estimate controls the effect of the residual,
which vanishes at the frozen parameter.
-/
@[expose] public section
namespace Kahler
open Set MeasureTheory Filter
open scoped Topology

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {f : X → ℝ} {y : ℝ → X → ℝ} {P : ℝ}

private theorem pairing_sq {v : X → ℝ} (cf : Continuous f) (cv : Continuous v) :
    |∫ x, f x * v x ∂μ| ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * ∫ x, v x ^ 2 ∂μ := by
  have int {g : X → ℝ} (h : Continuous g) : Integrable g μ :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [sq_abs]
  exact integral_gram (int (cf.pow 2)) (int (cv.pow 2)) (int (cf.mul cv))
    (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) (fun x => (mul_pow (f x) (v x) 2).le)

/-- A Poincaré bound for a Poisson solution controls its second moment
by the source. This also covers vanishing energy. -/
theorem poisson_second_moment {v : X → ℝ} (cf : Continuous f) (cv : Continuous v)
    (poin : (∫ x, v x ^ 2 ∂μ) ≤ P * ∫ x, f x * v x ∂μ) (hp : 0 ≤ P) :
    (∫ x, v x ^ 2 ∂μ) ≤ P ^ 2 * ∫ x, f x ^ 2 ∂μ := by
  have hv : 0 ≤ ∫ x, v x ^ 2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  rcases hv.eq_or_lt with e|pos
  · exact e.ge.trans (mul_nonneg (sq_nonneg _) (integral_nonneg (fun _ => sq_nonneg _)))
  apply le_of_mul_le_mul_right _ pos
  rw [← sq, mul_assoc]
  have bound := poin.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hp)
  refine (pow_le_pow_left₀ hv bound 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (pairing_sq cf cv) (sq_nonneg _)

/-- The residual is allowed to depend on the base parameter t.
Continuity holds up to both endpoints of the segment. -/
theorem continuous_poisson_pairing (cf : Continuous f)
    (cy : ∀ t ∈ Icc (0 : ℝ) 1, Continuous (y t))
    (poin : ∀ t ∈ Icc (0 : ℝ) 1, (∫ x, y t x ^ 2 ∂μ) ≤ P * ∫ x, f x * y t x ∂μ)
    (hp : 0 ≤ P)
    (remainder : ∀ t ∈ Icc (0 : ℝ) 1, ∃ R : ℝ → X → ℝ,
      ContinuousOn (Function.uncurry R) (Icc (0 : ℝ) 1 ×ˢ univ) ∧
      (∀ x, R t x = 0) ∧ ∀ s ∈ Icc (0 : ℝ) 1,
        (∫ x, f x * y s x ∂μ) - (∫ x, f x * y t x ∂μ) = ∫ x, R s x * y s x ∂μ) :
    ContinuousOn (fun t => ∫ x, f x * y t x ∂μ) (Icc (0 : ℝ) 1) := by
  intro t ht
  obtain ⟨R,cr,zero,eq⟩ := remainder t ht
  let C := P ^ 2 * ∫ x, f x ^ 2 ∂μ
  have cont : ContinuousOn (fun s => ∫ x, R s x ^ 2 ∂μ) (Icc (0 : ℝ) 1) :=
    continuousOn_integral_of_compact_support (μ := μ) isCompact_univ (cr.pow 2)
      (fun _ x _ hx => absurd (mem_univ x) hx)
  have small : Tendsto (fun s => Real.sqrt ((∫ x, R s x ^ 2 ∂μ) * C))
      (𝓝[Icc 0 1] t) (𝓝 0) := by
    simpa only [zero, zero_pow (by decide : 2 ≠ 0), integral_zero, zero_mul, Real.sqrt_zero]
      using ((cont t ht).tendsto.mul_const C).sqrt
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ small
  filter_upwards [self_mem_nhdsWithin] with s hs
  have cs : Continuous (R s) :=
    cr.comp_continuous (continuous_const.prodMk continuous_id) fun _ => ⟨hs,mem_univ _⟩
  rw [Real.dist_eq, eq s hs]
  exact Real.le_sqrt_of_sq_le ((pairing_sq cs (cy s hs)).trans
    (mul_le_mul_of_nonneg_left (poisson_second_moment cf (cy s hs) (poin s hs) hp)
      (integral_nonneg fun _ => sq_nonneg _)))

end Kahler
