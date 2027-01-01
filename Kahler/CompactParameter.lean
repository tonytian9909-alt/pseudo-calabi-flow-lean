module

public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Prod

/-! # Differentiating integrals with polynomial time dependence

On a common time neighbourhood, a degree bound gives an exact expansion
in terms of finitely many time slices. Integrability is needed only at
the chosen nodes. In particular, a continuous slice on a compact space
works for any finite measure, including product measures.
-/
@[expose] public section
namespace Kahler.CompactParameter
open Set Filter MeasureTheory Polynomial
open scoped Topology

variable {K ι : Type*} {a : ℝ} {s : Set ℝ} {n : ℕ} {f : ℝ → K → ℝ} {g : K → ℝ}

/-- All parameters use the same nodes and the same basis, even when no
regularity of the coefficients of the individual polynomials is known. -/
theorem interpolate (hs : s ∈ 𝓝 a)
    (poly : ∀ x, ∃ p : Polynomial ℝ, p.natDegree ≤ n ∧ ∀ t ∈ s, f t x = p.eval t) :
    ∃ (u : Finset ℝ) (b : ℝ → Polynomial ℝ), ↑u ⊆ s ∧ u.card = n + 1 ∧
      ∀ t ∈ s, ∀ x, f t x = ∑ i ∈ u, f i x * (b i).eval t := by
  obtain ⟨u, sub, card⟩ := (infinite_of_mem_nhds a hs).exists_subset_card_eq (n + 1)
  refine ⟨u, Lagrange.basis u id, sub, card, fun t ht x => ?_⟩
  obtain ⟨p, degree, eq⟩ := poly x
  have lt : p.degree < ↑u.card := by
    apply degree_le_natDegree.trans_lt
    rw [card, Nat.cast_withBot, Nat.cast_withBot, WithBot.coe_lt_coe]
    exact Nat.lt_succ_of_le degree
  have rep : p = Lagrange.interpolate u id (fun i => f i x) :=
    Lagrange.eq_interpolate_of_eval_eq _ Function.injective_id.injOn lt
      (fun i hi => (eq i (sub hi)).symm)
  rw [eq t ht, rep, Lagrange.interpolate_apply, eval_finsetSum]
  simp only [eval_mul, eval_C]

section Sums
variable {u : Finset ι} {v : ι → K → ℝ} {b : ι → ℝ → ℝ} {d : ι → ℝ}

/-- Identify the pointwise derivative from finitely many fixed slices. -/
theorem derivative_eq_sum
    (hb : ∀ i ∈ u, HasDerivAt (b i) (d i) a)
    (rep : ∀ᶠ t in 𝓝 a, ∀ x, f t x = ∑ i ∈ u, v i x * b i t)
    (hd : ∀ x, HasDerivAt (fun t => f t x) (g x) a) :
    ∀ x, g x = ∑ i ∈ u, v i x * d i := by
  intro x
  have h := HasDerivAt.fun_sum (u := u) fun i hi => (hb i hi).const_mul (v i x)
  exact (hd x).unique (h.congr_of_eventuallyEq (rep.mono fun _ eq => eq x))

variable [MeasurableSpace K] (μ : Measure K)

/-- A finite sum of separated variables needs no domination estimate. -/
theorem hasDerivAt_integral_of_sum
    (hv : ∀ i ∈ u, Integrable (v i) μ)
    (hb : ∀ i ∈ u, HasDerivAt (b i) (d i) a)
    (rep : ∀ᶠ t in 𝓝 a, ∀ x, f t x = ∑ i ∈ u, v i x * b i t)
    (hd : ∀ x, HasDerivAt (fun t => f t x) (g x) a) :
    HasDerivAt (fun t => ∫ x, f t x ∂μ) (∫ x, g x ∂μ) a := by
  have integrate (c : ι → ℝ) (w : K → ℝ) (eq : ∀ x, w x = ∑ i ∈ u, v i x * c i) :
      (∫ x, w x ∂μ) = ∑ i ∈ u, (∫ x, v i x ∂μ) * c i := by
    rw [funext eq, integral_finsetSum u (f := fun i x => v i x * c i)
      (fun i hi => (hv i hi).mul_const _)]
    exact Finset.sum_congr rfl fun i _ => integral_mul_const _ _
  rw [integrate d g (derivative_eq_sum hb rep hd)]
  have h := HasDerivAt.fun_sum (u := u) fun i hi => (hb i hi).const_mul (∫ x, v i x ∂μ)
  exact h.congr_of_eventuallyEq (rep.mono fun t eq => integrate (fun i => b i t) (f t) eq)

end Sums

/-- The measure need not be finite if the slices are integrable. -/
theorem hasDerivAt_integral_of_integrable [MeasurableSpace K] (μ : Measure K)
    (hs : s ∈ 𝓝 a) (hi : ∀ t ∈ s, Integrable (f t) μ)
    (poly : ∀ x, ∃ p : Polynomial ℝ, p.natDegree ≤ n ∧ ∀ t ∈ s, f t x = p.eval t)
    (hd : ∀ x, HasDerivAt (fun t => f t x) (g x) a) :
    HasDerivAt (fun t => ∫ x, f t x ∂μ) (∫ x, g x ∂μ) a := by
  obtain ⟨u, b, sub, _, rep⟩ := interpolate hs poly
  exact hasDerivAt_integral_of_sum μ (u := u) (v := f)
    (fun i h => hi i (sub h)) (fun i _ => (b i).hasDerivAt a)
    (Eventually.mono hs rep) hd

/-- Continuity of the spatial slices implies continuity of the derivative. -/
theorem continuous_derivative [TopologicalSpace K]
    (hs : s ∈ 𝓝 a) (cont : ∀ t ∈ s, Continuous (f t))
    (poly : ∀ x, ∃ p : Polynomial ℝ, p.natDegree ≤ n ∧ ∀ t ∈ s, f t x = p.eval t)
    (hd : ∀ x, HasDerivAt (fun t => f t x) (g x) a) : Continuous g := by
  obtain ⟨u, b, sub, _, rep⟩ := interpolate hs poly
  rw [funext (derivative_eq_sum (u := u) (v := f) (fun i _ => (b i).hasDerivAt a)
    (Eventually.mono hs rep) hd)]
  exact continuous_finsetSum u fun i h => (cont i (sub h)).mul continuous_const

/-- Differentiate at a single time using a common polynomial time
neighbourhood and continuous slices on a compact parameter space. -/
theorem hasDerivAt_integral [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K]
    [OpensMeasurableSpace K] (μ : Measure K) [IsFiniteMeasure μ]
    (hs : s ∈ 𝓝 a) (cont : ∀ t ∈ s, Continuous (f t))
    (poly : ∀ x, ∃ p : Polynomial ℝ, p.natDegree ≤ n ∧ ∀ t ∈ s, f t x = p.eval t)
    (hd : ∀ x, HasDerivAt (fun t => f t x) (g x) a) :
    HasDerivAt (fun t => ∫ x, f t x ∂μ) (∫ x, g x ∂μ) a :=
  hasDerivAt_integral_of_integrable μ hs
    (fun t ht => (cont t ht).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    poly hd

/-- On a measurable domain all the data may be restricted to that domain. -/
theorem hasDerivAt_setIntegral [MeasurableSpace K] (μ : Measure K)
    {D : Set K} (meas : MeasurableSet D) (hs : s ∈ 𝓝 a)
    (hi : ∀ t ∈ s, IntegrableOn (f t) D μ)
    (poly : ∀ x ∈ D, ∃ p : Polynomial ℝ, p.natDegree ≤ n ∧ ∀ t ∈ s, f t x = p.eval t)
    (hd : ∀ x ∈ D, HasDerivAt (fun t => f t x) (g x) a) :
    HasDerivAt (fun t => ∫ x in D, f t x ∂μ) (∫ x in D, g x ∂μ) a := by
  simp_rw [← integral_indicator meas]
  refine hasDerivAt_integral_of_integrable μ (n := n) hs
    (fun t ht => (hi t ht).integrable_indicator meas) ?_ ?_
  · intro x
    by_cases hx : x ∈ D
    · simpa only [indicator_of_mem hx] using poly x hx
    · exact ⟨0, by simp, fun _ _ => by simp [hx]⟩
  · intro x
    by_cases hx : x ∈ D
    · simpa only [indicator_of_mem hx] using hd x hx
    · simpa only [indicator_of_notMem hx] using hasDerivAt_const a (0 : ℝ)

/-- The outer integral is over the fixed unit segment. Only the spatial
measure is arbitrary. Fubini applies separately to each nearby slice
and to the derivative at the chosen time. -/
theorem hasDerivAt_intervalIntegral_integral {M : Type*} [MetricSpace M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] (μ : Measure M) [IsFiniteMeasure μ]
    {f : ℝ → ℝ → M → ℝ} {g : ℝ → M → ℝ} (hs : s ∈ 𝓝 a)
    (cont : ∀ t ∈ s, ContinuousOn (Function.uncurry (f t)) (Icc (0:ℝ) 1 ×ˢ univ))
    (gc : ContinuousOn (Function.uncurry g) (Icc (0:ℝ) 1 ×ˢ univ))
    (poly : ∀ r ∈ Icc (0:ℝ) 1, ∀ x, ∃ p : Polynomial ℝ, p.natDegree ≤ n ∧
      ∀ t ∈ s, f t r x = p.eval t)
    (hd : ∀ r ∈ Icc (0:ℝ) 1, ∀ x, HasDerivAt (fun t => f t r x) (g r x) a) :
    HasDerivAt (fun t => ∫ r in (0:ℝ)..1, ∫ x, f t r x ∂μ) (∫ r in (0:ℝ)..1, ∫ x, g r x ∂μ) a := by
  let D := Icc (0:ℝ) 1 ×ˢ (univ : Set M)
  have compact : IsCompact D := isCompact_Icc.prod isCompact_univ
  have eq (w : ℝ → M → ℝ) (hw : ContinuousOn (Function.uncurry w) D) :
      (∫ z in D, Function.uncurry w z ∂volume.prod μ) = ∫ r in (0:ℝ)..1, ∫ x, w r x ∂μ := by
    rw [setIntegral_prod _ (hw.integrableOn_compact compact),
      intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
    simp only [Measure.restrict_univ, Function.uncurry_apply_pair]
  have h := hasDerivAt_setIntegral (volume.prod μ) (f := fun t => Function.uncurry (f t))
    (g := Function.uncurry g) (n := n) compact.measurableSet hs
    (fun t ht => (cont t ht).integrableOn_compact compact)
    (fun z hz => poly z.1 hz.1 z.2) (fun z hz => hd z.1 hz.1 z.2)
  rw [← eq g gc]
  exact h.congr_of_eventuallyEq (Eventually.mono hs fun t ht => (eq _ (cont t ht)).symm)

end Kahler.CompactParameter
