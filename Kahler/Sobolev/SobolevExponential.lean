module

public import Kahler.ChartFirstBound
public import Kahler.GlobalMorrey
public import Kahler.Sobolev.Sobolev
public import Kahler.Sobolev.MorreyDimension
import Kahler.Sobolev.SobolevVolume
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Morrey bounds for a scalar and its exponential

The input uses the unnormalized volume and the complex gradient length.
Only the moment bounds are converted to probability units. The same
Morrey exponent works for the scalar and the density difference.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Metric Set

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- A single point controlled by the moment suffices to recover the
supremum from a Hölder seminorm, even on a disconnected compact space. -/
theorem abs_le_of_moment_of_holder {μ : Measure X} [IsProbabilityMeasure μ]
    {q α B H : ℝ} (hq : 0 < q) (hα : 0 ≤ α) (hB : 0 ≤ B) (hH : 0 ≤ H)
    {f : X → ℝ} (hf : Continuous f) (size : moment μ q (fun x => |f x|) ≤ B ^ q)
    (diff : ∀ x y, |f x - f y| ≤ H * dist x y ^ α) (x : X) :
    |f x| ≤ H * diam (univ : Set X) ^ α + B := by
  obtain ⟨y,hy⟩ := exists_le_integral (integrable_pow (μ := μ) hf.abs hq.le)
  have base := (Real.rpow_le_rpow_iff (abs_nonneg (f y)) hB hq).mp (hy.trans size)
  have d := dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ x) (mem_univ y)
  have osc := (diff x y).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg d hα) hH)
  simpa only [sub_zero] using (abs_sub_le (f x) (f y) 0).trans
    (add_le_add osc (show |f y - 0| ≤ B by rwa [sub_zero]))

namespace ComplexCover.Potential

variable {κ : Type*} [Fintype κ] [Nonempty X] {n : ℕ} {a : ComplexCover (Fin n) κ X}
  (b : a.Potential) (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]

/-- The bound is uniform on a background Sobolev ball. No equation
or normalization of the functions is required. -/
theorem sobolev_holder (lip : ∀ i, ChartBiLip (a.e i)) (hn : 0 < n)
    {q C : ℝ} (hq : 2 * (n : ℝ) < q) (hc : 0 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ f, a.Twice f → sobolev (b.volume ν) q f (b.length f) ≤ C →
      (∀ x, |f x| ≤ K) ∧ ∀ x y, |f x - f y| ≤ K * dist x y ^ (1 - 2 * (n : ℝ) / q) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have one : 1 ≤ q := by linarith
  have pos := zero_lt_one.trans_le one
  have gain := sub_pos.mpr ((div_lt_one pos).mpr hq)
  have dim := morrey_exponent n q
  let S := {f | a.Twice f ∧ sobolev (b.volume ν) q f (b.length f) ≤ C}
  let B := (b.volume ν univ)⁻¹.toReal ^ q⁻¹ * C
  have hB : 0 ≤ B := mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) hc
  have caps (f) (hf : f ∈ S) :
      moment (b.probability ν) q (fun x => |f x|) ≤ B ^ q ∧
      moment (b.probability ν) q (b.length f) ≤ B ^ q := by
    have h : sobolev (b.probability ν) q f (b.length f) ≤ B := by
      rw [probability, sobolev_smul_measure _ _ _ _ (b.length_nonneg f)]
      exact mul_le_mul_of_nonneg_left hf.2 (Real.rpow_nonneg ENNReal.toReal_nonneg _)
    have v := moment_nonneg (b.probability ν) q (fun x => abs_nonneg (f x))
    have g := moment_nonneg (b.probability ν) q (b.length_nonneg f)
    exact ⟨(Real.rpow_inv_le_iff_of_pos v hB pos).mp
        ((le_add_of_nonneg_right (Real.rpow_nonneg g _)).trans h),
      (Real.rpow_inv_le_iff_of_pos g hB pos).mp
        ((le_add_of_nonneg_left (Real.rpow_nonneg v _)).trans h)⟩
  have localBound (i : κ) (D : Set (Fin n → ℂ)) (hd : IsCompact D) (sub : D ⊆ (a.e i).source) :
      ∃ A : ℝ, 0 ≤ A ∧ ∀ f ∈ S, Morrey.FirstBound ν D q A (f ∘ a.e i) := by
    obtain ⟨L,hL,bd⟩ := b.chart_firstBound_factor ν i hd sub pos.le
    exact ⟨L * B ^ q, mul_nonneg hL (Real.rpow_nonneg hB _),
      fun f hf => bd f hf.1 (caps f hf).1 (caps f hf).2⟩
  have reg : ∀ f ∈ S, ∀ i, ContDiffOn ℝ 1 (f ∘ a.e i) (a.e i).source :=
    fun _ hf i => (hf.1 i).of_le (by decide)
  obtain ⟨H,hH,diff⟩ := global_morrey ν lip reg one (by rwa [dim]) localBound
  rw [dim] at diff
  let A := H * diam (univ : Set X) ^ (1 - 2 * (n : ℝ) / q) + B
  refine ⟨max (H+1) A, lt_max_of_lt_left (by linarith), fun f hf h => ?_⟩
  have mem : f ∈ S := ⟨hf,h⟩
  exact ⟨fun x => (abs_le_of_moment_of_holder pos gain.le hB hH (a.continuous_test hf)
      (caps f mem).1 (diff f mem) x).trans (le_max_right _ _),
    fun x y => (diff f mem x y).trans (mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _))
      (Real.rpow_nonneg dist_nonneg _))⟩

/-- On the scalar ball of radius H the exponential has Lipschitz
constant exp H. Comparing to zero also controls the density defect. -/
theorem sobolev_exp_sub_one (lip : ∀ i, ChartBiLip (a.e i)) (hn : 0 < n)
    {q C : ℝ} (hq : 2 * (n : ℝ) < q) (hc : 0 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ f, a.Twice f → sobolev (b.volume ν) q f (b.length f) ≤ C →
      (∀ x, |Real.exp (f x) - 1| ≤ K) ∧ ∀ x y,
      |(Real.exp (f x) - 1) - (Real.exp (f y) - 1)| ≤ K * dist x y ^ (1 - 2 * (n : ℝ) / q) := by
  obtain ⟨H,hH,bd⟩ := b.sobolev_holder ν lip hn hq hc
  have cmp {u v : ℝ} (hu : u ≤ H) (hv : v ≤ H) :
      |Real.exp u - Real.exp v| ≤ Real.exp H * |u-v| := by
    have der : ∀ z ∈ Iic H, ‖deriv Real.exp z‖ ≤ Real.exp H := fun z hz => by
      rw [Real.deriv_exp, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr hz
    simpa only [Real.norm_eq_abs] using (convex_Iic H).norm_image_sub_le_of_norm_deriv_le
      (fun z _ => Real.differentiableAt_exp) der (mem_Iic.mpr hv) (mem_Iic.mpr hu)
  refine ⟨Real.exp H * H, mul_pos (Real.exp_pos _) hH, fun f hf h => ?_⟩
  obtain ⟨sup,diff⟩ := bd f hf h
  have le (x) := (le_abs_self (f x)).trans (sup x)
  constructor
  · intro x
    have bound := cmp (le x) hH.le
    rw [Real.exp_zero, sub_zero] at bound
    exact bound.trans (mul_le_mul_of_nonneg_left (sup x) (Real.exp_pos _).le)
  · intro x y
    rw [sub_sub_sub_cancel_right, mul_assoc]
    exact (cmp (le x) (le y)).trans (mul_le_mul_of_nonneg_left (diff x y) (Real.exp_pos _).le)

end ComplexCover.Potential
end Kahler
