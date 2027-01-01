module

public import Kahler.CompactIntegral
public import Kahler.Density
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith

/-! # The exponential pressure normalization

The reference measure in (3.7) and (5.7) is fixed. The measure in
the distributional equation of Lemma 5.12 is generally different.
-/
@[expose] public section
noncomputable section
namespace PCF.ParabolicTheory
open MeasureTheory Set Filter Kahler
open scoped Topology

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {P S : X → ℝ} {V A : ℝ}

/-- The additive constant joining the paper's pressure to the convention
in which the velocity is F plus a pressure and a scalar. -/
theorem pressure_from_opposite (p : X → ℝ)
    (hm : 0 < ∫ x, Real.exp (-p x) ∂ν) (hv : 0 < V) :
    ∃ c : ℝ, (∫ x, Real.exp (c - p x) ∂ν) = V := by
  let N := ∫ x, Real.exp (-p x) ∂ν
  refine ⟨Real.log (V/N), ?_⟩
  simp_rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (show 0 < V/N from div_pos hv hm)]
  rw [integral_const_mul, div_mul_cancel₀ _ hm.ne']

private theorem comparison_exp (hp : Integrable (fun x => Real.exp (P x)) ν)
    (hs : Integrable (fun x => Real.exp (S x)) ν)
    (hm : (∫ x, Real.exp (P x) ∂ν) = ∫ x, Real.exp (S x) ∂ν)
    (hv : 0 < ∫ x, Real.exp (S x) ∂ν) {a : ℝ} (h : ∀ x, S x + a ≤ P x) : a ≤ 0 := by
  have e : (∫ x, Real.exp (S x) * Real.exp a ∂ν) ≤ ∫ x, Real.exp (P x) ∂ν :=
    integral_mono (hs.mul_const _) hp fun x => by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (h x)
  rw [integral_mul_const, hm] at e
  exact Real.exp_le_one_iff.mp (le_of_mul_le_mul_left (by simpa using e) hv)

/-- Equal positive exponential integrals control the difference directly,
including its additive constant, as needed in Lemma 5.6. -/
theorem pressure_difference_bound (hp : Integrable (fun x => Real.exp (P x)) ν)
    (hs : Integrable (fun x => Real.exp (S x)) ν)
    (hm : (∫ x, Real.exp (P x) ∂ν) = ∫ x, Real.exp (S x) ∂ν)
    (hv : 0 < ∫ x, Real.exp (S x) ∂ν)
    (osc : ∀ x y, |(P x - S x) - (P y - S y)| ≤ A) (x : X) :
    |P x - S x| ≤ A := by
  have u : P x - S x - A ≤ 0 := comparison_exp hp hs hm hv fun y => by
    linarith only [(abs_le.mp (osc x y)).2]
  have l : S x - P x - A ≤ 0 := comparison_exp hs hp hm.symm (hm.symm ▸ hv) fun y => by
    linarith only [(abs_le.mp (osc x y)).1]
  exact abs_le.mpr ⟨by linarith only [l], sub_nonpos.mp u⟩

section
variable [TopologicalSpace X] [CompactSpace X] [OpensMeasurableSpace X]
  [IsFiniteMeasure ν] {I : Set ℝ} {r : ℝ} {p Q : ℝ → X → ℝ}

/-- Derive (5.7) by differentiating (3.7) under the integral sign.
The sign in the velocity of p is the convention Q = −δP. -/
theorem pressure_normalization_deriv (hr : r ∈ interior I)
    (hp : ContinuousOn (Function.uncurry p) (I ×ˢ univ))
    (hq : ContinuousOn (Function.uncurry Q) (interior I ×ˢ univ))
    (hd : ∀ s ∈ interior I, ∀ x, HasDerivAt (fun j => p j x) (-Q s x) s)
    (hn : ∀ s ∈ I, (∫ x, Real.exp (p s x) ∂ν) = V) :
    (∫ x, Q r x * Real.exp (p r x) ∂ν) = 0 := by
  let u (s : ℝ) (x : X) := Real.exp (p s x)
  let v (s : ℝ) (x : X) := -(Q s x * u s x)
  have cu : ContinuousOn (Function.uncurry u) (I ×ˢ univ) := hp.rexp
  have cv : ContinuousOn (Function.uncurry v) (interior I ×ˢ univ) :=
    (hq.mul (cu.mono (prod_mono interior_subset Subset.rfl))).neg
  have d (s : ℝ) (hs : s ∈ interior I) (x : X) : HasDerivAt (fun j => u j x) (v s x) s := by
    simpa only [u, v, mul_neg, neg_mul, mul_comm] using (hd s hs x).exp
  have de := TimeIntegral.integral_deriv (ν := ν) cu cv d hr
  have k : (fun s => ∫ x, u s x ∂ν) =ᶠ[𝓝 r] (fun _ => V) := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hr] with s hs using hn s hs
  have z := de.unique ((hasDerivAt_const r V).congr_of_eventuallyEq k)
  simpa only [v, u, integral_neg, neg_eq_zero] using z

end
end PCF.ParabolicTheory
