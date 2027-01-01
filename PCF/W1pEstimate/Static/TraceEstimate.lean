module

public import PCF.W1pEstimate.Static.TraceIntegration
import Mathlib.Tactic.Linarith

/-! # Lemma 4.1 from local contractions and three Green formulas

The background data determine the coefficients, independently of the
slice. There is no evolution equation or pressure in this module.
-/
@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.Static.Trace
open MeasureTheory Kahler Kahler.Wedge

variable {M E : Type*} [MeasurableSpace M] [MetricSpace M] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {N : ℕ} {μ : Measure M} {p l B V : ℝ}
  {W T g : M → ℝ}

/-- Only scalar contractions must be continuous. A different
diagonal frame may be used at every point. -/
structure FrameContinuity (p l : ℝ) (W T : M → ℝ)
    (s : M → LocalFrame N E) : Prop where
  cw : Continuous W
  ct : Continuous T
  cx : Continuous fun x => (s x).X
  cj : Continuous fun x => (s x).J
  ca : Continuous fun x => (s x).A
  cz : Continuous fun x => (s x).Z
  cd : Continuous fun x => (s x).D
  cl : Continuous fun x => (s x).Δu
  cf : Continuous fun x => (s x).ΔF
  cΛ : Continuous fun x => (s x).wedgeH p l

/-- The three integration identities for the common observable W T. -/
structure FrameTests (μ : Measure M) (p l : ℝ) (W T : M → ℝ)
    (s : M → LocalFrame N E) : Prop extends FrameContinuity p l W T s where
  greenU : Green μ (W*T) (fun x => (s x).Δu) (fun x => (s x).X)
  greenF : Green μ (W*T) (fun x => (s x).ΔF) (fun x => (s x).J)
  greenH : Green μ (W*T) (fun x => W x * ((s x).wedgeH p l + (s x).A))
    (fun x => W x * (s x).Z)

/-- Local identities and the global tests used by the estimate.
The moving gradient length g is given separately for comparison with other estimates. -/
structure FrameData (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (N : ℕ) (μ : Measure M) (p l B : ℝ) (W T g : M → ℝ) where
  s : M → LocalFrame N E
  tr : ∀ x, (s x).T = T x
  grad : ∀ x, (s x).Y = g x ^ 2
  curvature : ∀ x i j, -B ≤ (s x).R i j
  identities : ∀ x, (s x).Identities p l (W x)
  cg : Continuous g
  positive : ∀ x, 0 < W x
  nonneg : ∀ x, 0 ≤ g x
  tests : FrameTests μ p l W T s

namespace FrameData

theorem tr_pos (d : FrameData E N μ p l B W T g) (hn : 0 < N) (x : M) : 0 < T x :=
  (d.s x).T_pos hn |>.trans_eq (d.tr x)

variable [CompactSpace M] [BorelSpace M] [IsFiniteMeasure μ]

/-- Construct the signed test used both in the metric comparison and
the small-density branch. No integrated inequalities are assumed. -/
def test (d : FrameData E N μ p l B W T g) (hn : 0 < N) (hp : 1 < p) (hb : 0 ≤ B) :
    Test p l (((N : ℝ)+1)*B) N (mixed μ p (W*T) T) (moment μ p (W*T))
      (mixed μ p (W*T) (fun x => g x ^ 2)) := by
  have t := d.tests
  refine Test.of_green (t.cw.mul t.ct) t.cw t.ct t.cx (d.cg.pow 2) t.cj t.ca t.cz t.cd
    t.cl t.cf t.cΛ (fun x => mul_pos (d.positive x) (d.tr_pos hn x))
    (fun x => (d.positive x).le) (fun _ => rfl)
    (fun x => metric_nonneg (d.s x).w_nonneg _) (fun x => sq_nonneg _)
    (fun x => pair_nonneg (d.s x).w_nonneg _) (fun x => remainder_nonneg (d.s x).w_nonneg)
    ?_ ?_ ?_ t.greenU t.greenF t.greenH
  · intro x
    rw [← d.grad]
    exact metric_gram (d.s x).w_nonneg _ _
  · intro x
    rw [← d.tr]
    exact pair_gram_le (d.s x).w_nonneg _ _
  · intro x
    rw [← d.tr]
    exact (d.s x).tested (d.positive x).le (zero_le_one.trans hp.le) hb
      (d.curvature x) (d.identities x)

end FrameData

/-- Removing exp(−λφ−pF) with the same two constants for all slices. -/
theorem weight_bounds {φ F A D T : ℝ} (hl : 0 ≤ l) (hp : 0 ≤ p)
    (ha : |φ| ≤ A) (hd : |F| ≤ D) (ht : 0 ≤ T) :
    let u := Real.exp (-l*φ-p*F)*T
    let K := l*A+p*D
    Real.exp (-K)*u ≤ T ∧ T ≤ Real.exp K*u := by
  have h := abs_le.mp ((abs_add_le (l*φ) (p*F)).trans (add_le_add
    (by rw [abs_mul, abs_of_nonneg hl]; exact mul_le_mul_of_nonneg_left ha hl)
    (by rw [abs_mul, abs_of_nonneg hp]; exact mul_le_mul_of_nonneg_left hd hp) :
      |l*φ| + |p*F| ≤ l*A + p*D))
  dsimp only
  rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
  exact ⟨mul_le_of_le_one_left ht (Real.exp_le_one_iff.mpr (by linarith)),
    le_mul_of_one_le_left ht (Real.one_le_exp (by linarith))⟩

/-- An explicit slice-uniform version of (4.7). The bound for φ must
be provided in the chosen normalization, uniformly in the slice. -/
theorem from_frames [CompactSpace M] [BorelSpace M] [IsFiniteMeasure μ]
    (hp : 1 < p) (hb : 0 ≤ B) (hn : 0 < N) (hv : 0 < V)
    {A D : ℝ} {φ F : M → ℝ} (ha : ∀ x, |φ x| ≤ A) (hd : ∀ x, |F x| ≤ D)
    (vol : μ.real Set.univ ≤ V)
    (weight : ∀ x, W x = Real.exp (-(parameters hp hb hn hv A D).l * φ x - p*F x))
    (d : FrameData E N μ p (parameters hp hb hn hv A D).l B W T g) :
    moment μ (p+1) T ≤ (parameters hp hb hn hv A D).traceCost *
      (moment μ (2*(p+1)) g + 1) := by
  let b := parameters hp hb hn hv A D
  have hw (x : M) : b.m * (W*T) x ≤ T x ∧ T x ≤ b.M * (W*T) x := by
    rw [Pi.mul_apply, weight]
    exact weight_bounds b.hl (zero_le_one.trans hp.le) (ha x) (hd x) (d.tr_pos hn x).le
  exact b.from_test vol (d.tests.cw.mul d.tests.ct) d.tests.ct d.cg
    (fun x => (mul_pos (d.positive x) (d.tr_pos hn x)).le)
    (fun x => (d.tr_pos hn x).le) d.nonneg (fun x => (hw x).1) (fun x => (hw x).2)
    (d.test hn hp hb)

end PCF.ContinuationEstimates.Static.Trace
