module

public import Kahler.LocalTrace
public import Kahler.CoverCutoffGreen
public import Kahler.CoverLog
import Kahler.TraceOrder
import Kahler.CoverShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Local trace transfer by a logarithmic test

The background k controls the cutoff, the metric g contracts both forms
and supplies the integration measure. No comparison of g and k is needed.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MeasureTheory Set

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X]
  [Fintype κ] [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover ι κ X} {k u : a.Potential} {φ ξ : X → ℝ}
  {J S : Set X} {r B K : ℝ}
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

include w in
/-- Transfer a nonnegative source from the plateau to the support neighborhood.
The square of the logarithmic gradient absorbs the mixed term from Green's formula. -/
theorem ScaledCutoff.integral_transfer (c : k.ScaledCutoff J S r K ξ)
    (hr : 0 ≤ r) (hj : MeasurableSet J) (hs : MeasurableSet S) (g : a.Potential)
    {q F G : X → ℝ} (hq : a.Twice q) (cf : Continuous F) (cg : Continuous G)
    (pf : ∀ x, 0 ≤ F x) (pg : ∀ x, 0 ≤ G x)
    (op : ∀ x ∈ S, F x + r * (g.laplacian q x + (g.length q x)^2) ≤ G x) :
    (∫ x in J, F x ∂g.probability ν) ≤
      (∫ x in S, G x ∂g.probability ν) + 2 * (r * ∫ x, (g.length ξ x)^2 ∂g.probability ν) := by
  have int {f : X → ℝ} (hf : Continuous f) : Integrable f (g.probability ν) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have sq {f : X → ℝ} (hf : a.Twice f) : Continuous (fun x => (g.length f x)^2) :=
    (g.continuous_length (f := f) fun i => (hf i).of_le (by norm_num)).pow 2
  have cx := (a.continuous_test c.twice).pow 2
  have il : Integrable (fun x => ξ x ^ 2 * g.laplacian q x) (g.probability ν) :=
    int (cx.mul (g.continuous_laplacian hq))
  have ie : Integrable (fun x => ξ x ^ 2 * (g.length q x)^2) (g.probability ν) :=
    int (cx.mul (sq hq))
  have green := g.cutoff_green_le w ν hq c.twice
  rw [integral_add (ie.div_const 2) ((int (sq c.twice)).const_mul 2),
    integral_div, integral_const_mul] at green
  have pos : 0 ≤ ∫ x, ξ x ^ 2 * (g.length q x)^2 ∂g.probability ν :=
    integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have cmp : (∫ x in J, F x ∂g.probability ν) +
      r * ∫ x, (ξ x ^ 2 * g.laplacian q x + ξ x ^ 2 * (g.length q x)^2) ∂g.probability ν ≤
      ∫ x in S, G x ∂g.probability ν := by
    have isum : Integrable (fun x => ξ x ^ 2 * g.laplacian q x +
        ξ x ^ 2 * (g.length q x)^2) (g.probability ν) := il.add ie
    rw [← integral_indicator hj, ← integral_indicator hs, ← integral_const_mul,
      ← integral_add ((int cf).indicator hj) (isum.const_mul _)]
    refine integral_mono (((int cf).indicator hj).add (isum.const_mul r))
      ((int cg).indicator hs) ?_
    intro x
    dsimp only
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx, ← mul_add, mul_left_comm r]
      have inner : J.indicator F x ≤ ξ x ^ 2 * F x := by
        by_cases h : x ∈ J
        · simp only [indicator_of_mem h, c.one x h, one_pow, one_mul, le_refl]
        rw [indicator_of_notMem h]
        exact mul_nonneg (sq_nonneg _) (pf x)
      refine (add_le_add_left inner _).trans ?_
      rw [← mul_add]
      exact (mul_le_mul_of_nonneg_left (op x hx) (sq_nonneg _)).trans
        (mul_le_of_le_one_left (pg x) (c.le x))
    · have outside : x ∉ tsupport ξ := fun t => hx (c.support t)
      have hJ : x ∉ J := fun t => outside (c.inner t)
      have hz : ξ x = 0 := (notMem_tsupport_iff_eventuallyEq.mp outside).eq_of_nhds
      simp [indicator_of_notMem hx, indicator_of_notMem hJ, hz]
  rw [integral_add il ie] at cmp
  linarith only [cmp, mul_le_mul_of_nonneg_left green hr, mul_nonneg hr pos]

include w in
/-- A potential difference bounded at scale r transfers the trace estimate
between the two nested regions, for every contracting metric g. -/
theorem Represents.cutoff_trace (h : k.Represents u φ) (hr : 0 < r) (hb : 0 ≤ B)
    (bound : ∀ x, |φ x| ≤ r * B) (c : k.ScaledCutoff J S r K ξ)
    (hj : MeasurableSet J) (hs : MeasurableSet S) (g : a.Potential) :
    (∫ x in J, Wedge.trace (u.frame g x).w ∂g.probability ν) ≤
      (1 + 2 * B) * (1 + 2 * K) * ∫ x in S, Wedge.trace (k.frame g x).w ∂g.probability ν := by
  let v (x : X) := 1 + B - φ x / r
  have hφ : a.Twice φ := fun i => (h.smooth i).of_le (by norm_num)
  have hv : a.Twice v := fun i => contDiffOn_const.sub ((hφ i).div_const r)
  have range (x : X) : 1 ≤ v x ∧ v x ≤ 1 + 2 * B := by
    have b : |φ x / r| ≤ B := by
      rw [abs_div, abs_of_pos hr, div_le_iff₀ hr, mul_comm B]
      exact bound x
    unfold v
    constructor <;> linarith only [(abs_le.mp b).1, (abs_le.mp b).2]
  obtain ⟨q, hq, eq⟩ := g.local_log isCompact_univ hv
    (fun x _ => zero_lt_one.trans_le (range x).1)
  let T (p : a.Potential) (x : X) := Wedge.trace (p.frame g x).w
  have pos (p : a.Potential) (x : X) : 0 ≤ T p x :=
    Finset.sum_nonneg fun i _ => (inv_pos.mpr ((p.frame g x).pos i)).le
  have lap (x : X) : r * g.laplacian v x = T k x - T u x := by
    have e : v = fun y => -r⁻¹ * φ y - (-(1 + B)) := by
      funext y
      unfold v
      simp only [div_eq_mul_inv]
      ring
    have lin : g.laplacian (fun y => -r⁻¹ * φ y) x = -r⁻¹ * g.laplacian φ x := by
      simpa only [zero_mul, add_zero] using! g.laplacian_linear hφ hφ (-r⁻¹) 0 x
    rw [e, g.laplacian_sub_const, lin, ← mul_assoc, mul_neg, mul_inv_cancel₀ hr.ne',
      neg_one_mul, h.laplacian_along, u.frame_T_re, k.frame_T_re, neg_sub]
  have p : 0 < 1 + 2 * B := by positivity
  have op (x : X) (_ : x ∈ S) :
      (1 + 2 * B)⁻¹ * T u x + r * (g.laplacian q x + (g.length q x)^2) ≤ T k x := by
    have vx := zero_lt_one.trans_le (range x).1
    rw [(eq x (mem_univ x)).2, ← mul_div_assoc, lap, sub_div]
    have small : (1 + 2 * B)⁻¹ * T u x ≤ T u x / v x := by
      rw [inv_mul_eq_div]
      exact div_le_div_of_nonneg_left (pos u x) vx (range x).2
    linarith only [small, div_le_self (pos k x) (range x).1]
  have cmp := c.integral_transfer (F := fun x => (1 + 2 * B)⁻¹ * T u x) w ν hr.le hj hs g hq
    (continuous_const.mul (u.continuous_trace_frame g)) (k.continuous_trace_frame g)
    (fun x => mul_nonneg (inv_pos.mpr p).le (pos u x)) (pos k) op
  rw [integral_const_mul, inv_mul_le_iff₀ p] at cmp
  refine cmp.trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ p.le
  linarith only [c.integral_le (μ := g.probability ν) g hs hr.le]

end Kahler.ComplexCover.Potential
