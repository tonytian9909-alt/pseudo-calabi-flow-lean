module

public import Kahler.Pluripotential.Plurisubharmonic
public import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Affine line submeans imply harmonic comparison

A centered submean inequality can be imposed before continuity is known.
Once continuity is available it gives comparison throughout every disc.
-/
@[expose] public section
namespace Kahler
open InnerProductSpace Metric Real
open scoped ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The center inequality on affine closed discs, including constant maps. -/
def CircleSubmeanOn (U : Set E) (u : E → ℝ) : Prop :=
  ∀ x v : E, ∀ r : ℝ, 0 < r → (∀ z ∈ closedBall (0:ℂ) r, x + z • v ∈ U) →
    u x ≤ Real.circleAverage (fun z : ℂ => u (x + z • v)) 0 r

/-- On the circle about y the squared norm agrees with an affine harmonic function. -/
theorem circleAverage_norm_sq (y : ℂ) (s : ℝ) :
    circleAverage (fun z : ℂ => ‖z‖^2) y s = ‖y‖^2 + s^2 := by
  let a (z : ℂ) := z * conj y + z * conj y + ((s^2 - ‖y‖^2 : ℝ) : ℂ)
  have harm : HarmonicOnNhd (fun z => (a z).re) (closedBall y |s|) := by
    intro z _
    have d : AnalyticAt ℂ a z :=
      ((analyticAt_id.mul analyticAt_const).add
        (analyticAt_id.mul analyticAt_const)).add analyticAt_const
    exact d.harmonicAt_re
  have eq : Set.EqOn (fun z : ℂ => ‖z‖^2) (fun z => (a z).re) (sphere y |s|) := by
    intro z hz
    have e : ‖z-y‖^2 = s^2 := by rw [← dist_eq_norm, mem_sphere.mp hz, sq_abs]
    simp only [a, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.conj_re,
      Complex.conj_im, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at e ⊢
    linarith only [e]
  rw [circleAverage_congr_sphere eq, harm.circleAverage_eq]
  simp only [a, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.conj_re,
    Complex.conj_im, Complex.sq_norm, Complex.normSq_apply]
  ring

/-- Submeans on interior subdiscs suffice for harmonic comparison on the whole disc.
Perturb by a small positive multiple of the squared norm to rule out interior maxima. -/
theorem disc_submean_compare {f H : ℂ → ℝ} {r : ℝ}
    (cf : ContinuousOn f (closedBall 0 r))
    (means : ∀ y : ℂ, ∀ s : ℝ, 0 < s → closedBall y s ⊆ ball 0 r → f y ≤ circleAverage f y s)
    (ch : ContinuousOn H (closedBall 0 r)) (harm : HarmonicOnNhd H (ball 0 r))
    (edge : ∀ z ∈ sphere 0 r, f z ≤ H z) (t : ℂ) (ht : t ∈ ball 0 r) : f t ≤ H t := by
  by_contra! bad
  have d : 0 < r^2 + 1 := by positivity
  obtain ⟨ε,hε,small⟩ := exists_between (div_pos (sub_pos.mpr bad) d)
  let q := fun z : ℂ => ‖z‖^2
  let g := f - H + ε • q
  have cq : Continuous q := continuous_id.norm.pow 2
  have cg : ContinuousOn g (closedBall 0 r) := (cf.sub ch).add (cq.const_smul _).continuousOn
  obtain ⟨y,hy,maxi⟩ := (isCompact_closedBall (0:ℂ) r).exists_isMaxOn
    ⟨t,ball_subset_closedBall ht⟩ cg
  have mid : y ∈ ball 0 r := by
    apply lt_of_le_of_ne (mem_closedBall.mp hy)
    intro eq
    have bd : f y ≤ H y := edge y (mem_sphere.mpr eq)
    have m : g t ≤ g y := maxi (ball_subset_closedBall ht)
    simp only [g, q, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      ← dist_zero_right y, eq] at m
    linarith only [m, bd, (lt_div_iff₀ d).mp small, hε, mul_nonneg hε.le (sq_nonneg ‖t‖)]
  obtain ⟨s,hs,sub⟩ := nhds_basis_closedBall.mem_iff.mp (isOpen_ball.mem_nhds mid)
  have sub' : closedBall y |s| ⊆ ball (0:ℂ) r := by rw [abs_of_pos hs]; exact sub
  have inc : sphere y |s| ⊆ closedBall (0:ℂ) r :=
    sphere_subset_closedBall.trans (sub'.trans ball_subset_closedBall)
  have mh : circleAverage H y s = H y :=
    InnerProductSpace.HarmonicOnNhd.circleAverage_eq (fun z hz => harm z (sub' hz))
  have mmax := circleAverage_mono_on_of_le_circle (a := g y) (R := s) (c := y)
    ((cg.mono inc).circleIntegrable') (fun _ hz => maxi (inc hz))
  have i1 : CircleIntegrable f y s := (cf.mono inc).circleIntegrable'
  have i2 : CircleIntegrable H y s := (ch.mono inc).circleIntegrable'
  have i3 : CircleIntegrable (ε • q) y s := (cq.const_smul _).continuousOn.circleIntegrable'
  have i : CircleIntegrable (f - H) y s := ((cf.sub ch).mono inc).circleIntegrable'
  unfold g at mmax
  rw [circleAverage_add i i3, circleAverage_sub i1 i2, mh, circleAverage_smul,
    show circleAverage q y s = _ from circleAverage_norm_sq y s] at mmax
  simp only [q, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at mmax
  linarith only [means y s hs sub, mmax, mul_pos hε (sq_pos_of_pos hs)]

/-- Translating the affine parametrization gives the interior subdisc inequalities.
No openness of the ambient set is needed. -/
theorem CircleSubmeanOn.psh {U : Set E} {u : E → ℝ}
    (h : CircleSubmeanOn U u) (cont : ContinuousOn u U) : ContinuousPSHOn U u := by
  refine ⟨cont,?_⟩
  intro x v _ r _ inside H ch harm edge
  let f := fun z : ℂ => u (x + z • v)
  have cf : ContinuousOn f (closedBall 0 r) :=
    cont.comp (continuous_const.add (continuous_id.smul continuous_const)).continuousOn inside
  refine disc_submean_compare cf ?_ ch harm edge
  intro y s hs sub
  rw [← circleAverage_map_add_const]
  have eq : (fun w : ℂ => f (w+y)) = fun w => u (x + y • v + w • v) := by
    funext w
    simp only [f, add_comm w y, add_smul, add_assoc]
  rw [eq]
  apply h (x + y • v) v s hs
  intro w hw
  rw [add_assoc, ← add_smul, add_comm y w]
  apply inside _ (ball_subset_closedBall (sub ?_))
  simpa only [mem_closedBall, dist_eq_norm, add_sub_cancel_right, sub_zero] using hw

end Kahler
