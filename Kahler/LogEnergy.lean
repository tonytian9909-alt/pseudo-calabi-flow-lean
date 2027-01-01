module

public import Kahler.CoverCutoff
public import Kahler.CoverCutoffGreen
public import Kahler.CoverLog
import Mathlib.Tactic.Linarith

/-! # The logarithmic Caccioppoli estimate on a complex cover

The Dirichlet terms use the moving probability. The mass on the right
uses the reference probability. Positivity and the differential inequality
are local, and the metric used to choose the cutoff is arbitrary.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open Set MeasureTheory

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X]
  [Fintype κ] [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover ι κ X} {b u k : a.Potential} {φ ξ g v : X → ℝ}
  {J S : Set X} {r K : ℝ}
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

include w in
/-- Integration of the nonlinear term with the exact absorption constants.
This version applies to any global test g with the indicated source bound. -/
theorem ScaledCutoff.energy (c : k.ScaledCutoff J S r K ξ)
    (hr : 0 ≤ r) (hj : MeasurableSet J) (u : a.Potential) (hg : a.Twice g)
    {A : ℝ}
    (bound : r * (∫ x, ξ x ^ 2 * (u.laplacian g x + (u.length g x)^2) ∂u.probability ν) ≤ A) :
    r * (∫ x in J, (u.length g x)^2 ∂u.probability ν) ≤
      4 * (r * ∫ x, (u.length ξ x)^2 ∂u.probability ν) + 2 * A := by
  have int {f : X → ℝ} (hf : Continuous f) : Integrable f (u.probability ν) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have cx := (a.continuous_test c.twice).pow 2
  have sq {f : X → ℝ} (hf : a.Twice f) : Continuous (fun x => (u.length f x)^2) :=
    (u.continuous_length (f := f) (fun i => (hf i).of_le (by norm_num))).pow 2
  have il : Integrable (fun x => ξ x ^ 2 * u.laplacian g x) (u.probability ν) := int (cx.mul (u.continuous_laplacian hg))
  have ie : Integrable (fun x => ξ x ^ 2 * (u.length g x)^2) (u.probability ν) := int (cx.mul (sq hg))
  have green := u.cutoff_green_le w ν hg c.twice
  rw [integral_add (ie.div_const 2) ((int (sq c.twice)).const_mul 2),
    integral_div, integral_const_mul] at green
  simp only [mul_add] at bound
  rw [integral_add il ie] at bound
  have inside : (∫ x in J, (u.length g x)^2 ∂u.probability ν) ≤
      ∫ x, ξ x ^ 2 * (u.length g x)^2 ∂u.probability ν := by
    refine le_trans (le_of_eq (setIntegral_congr_fun hj ?_))
      (setIntegral_le_integral ie (ae_of_all _ (fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _))))
    intro x hx
    simp only [c.one x hx, one_pow, one_mul]
  linarith only [mul_le_mul_of_nonneg_left inside hr, bound,
    mul_le_mul_of_nonneg_left green hr]

include w in
/-- Tian–Zheng (4.19) for positive classical supersolutions. The global
test agrees with the logarithm on J, even if v changes sign outside S. -/
theorem ScaledCutoff.log_energy (c : k.ScaledCutoff J S r K ξ)
    (hu : b.Represents u φ) (hr : 0 ≤ r) (hj : MeasurableSet J) (hs : MeasurableSet S)
    (hv : a.Twice v) (hp : ∀ x ∈ S, 0 < v x)
    (op : ∀ x ∈ S, r * (Real.exp (b.ratio u x) * u.laplacian v x) ≤ v x) :
    ∃ g : X → ℝ, a.Twice g ∧ (∀ x ∈ J, g x = Real.log (v x)) ∧
      r * (∫ x in J, (u.length g x)^2 ∂u.probability ν) ≤
        4 * (r * ∫ x, (u.length ξ x)^2 ∂u.probability ν) + 2 * (b.probability ν).real S := by
  obtain ⟨g,hg,eq⟩ := u.local_log (isClosed_tsupport ξ).isCompact hv
    (fun x hx => hp x (c.support hx))
  refine ⟨g,hg,fun x hx => (eq x (c.inner hx)).1,c.energy w ν hr hj u hg ?_⟩
  have cf := ((a.continuous_test c.twice).pow 2).mul ((u.continuous_laplacian hg).add
    ((u.continuous_length (f := g) fun i => (hg i).of_le (by norm_num)).pow 2))
  rw [hu.probability_ratio w ν, integral_exp_density (b.continuous_ratio u),
    ← integral_const_mul, ← integral_indicator_one hs]
  refine integral_mono
    ((continuous_const.mul ((b.continuous_ratio u).rexp.mul cf)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) ((integrable_const (1 : ℝ)).indicator hs) ?_
  intro x
  by_cases hx : x ∈ tsupport ξ
  · have h := c.support hx
    simp only [indicator_of_mem h, Pi.one_apply]
    rw [(eq x hx).2, ← mul_div_assoc, ← mul_div_assoc,
      ← mul_div_assoc, div_le_iff₀ (hp x h), one_mul, mul_left_comm (Real.exp _),
      mul_left_comm r]
    exact (mul_le_mul_of_nonneg_left (op x h) (sq_nonneg (ξ x))).trans
      (mul_le_of_le_one_left (hp x h).le (c.le x))
  · have hz : ξ x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hx).eq_of_nhds
    simp only [hz, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, mul_zero]
    exact indicator_nonneg (fun _ _ => zero_le_one) _

end Kahler.ComplexCover.Potential
