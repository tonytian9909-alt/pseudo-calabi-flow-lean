module

public import Kahler.UpperCircleTrace
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Locality of the circle submean condition for bounded functions

A positive quadratic perturbation rules out interior maxima. At each
interior point one subdisc suffices, so an open cover requires no
uniform lower bound on the radii.
-/
@[expose] public section
namespace Kahler
open Set Metric Real Filter MeasureTheory InnerProductSpace
open scoped Topology

theorem circleIntegrable_of_usc {f : ℂ → ℝ} {C r : ℝ} {x : ℂ}
    (usc : UpperSemicontinuousOn f (sphere x |r|))
    (bd : ∀ z ∈ sphere x |r|, |f z| ≤ C) : CircleIntegrable f x r := by
  have h := usc.comp (continuous_circleMap x r).continuousOn
    (show MapsTo (circleMap x r) univ (sphere x |r|) from
      fun t _ => circleMap_mem_sphere' x r t)
  rw [upperSemicontinuousOn_univ_iff] at h
  rw [CircleIntegrable, intervalIntegrable_iff_integrableOn_Ioc_of_le two_pi_pos.le]
  exact (integrable_const C).mono' h.measurable.aestronglyMeasurable
    (ae_of_all _ fun t => by rw [norm_eq_abs]; exact bd _ (circleMap_mem_sphere' x r t))

/-- Harmonic comparison at the centre from one circle per interior point. -/
theorem disc_submean_of_local {f : ℂ → ℝ} {r C : ℝ} (hr : 0 < r)
    (usc : UpperSemicontinuousOn f (closedBall 0 r))
    (bd : ∀ z ∈ closedBall 0 r, |f z| ≤ C)
    (means : ∀ y ∈ ball (0:ℂ) r, ∃ s : ℝ, 0 < s ∧ closedBall y s ⊆ closedBall 0 r ∧
      f y ≤ circleAverage f y s) : f 0 ≤ circleAverage f 0 r := by
  refine disc_compare_submean_of_usc hr (usc.mono sphere_subset_closedBall)
    (fun _ hz => bd _ (sphere_subset_closedBall hz)) ?_
  intro H harm edge
  by_contra! bad
  have d : 0 < r^2 + 1 := by positivity
  obtain ⟨ε,hε,small⟩ := exists_between (div_pos (sub_pos.mpr bad) d)
  let q := fun z : ℂ => ‖z‖^2
  let g := f - H + ε • q
  have cq : Continuous q := continuous_id.norm.pow 2
  have ch : Continuous H := continuousOn_univ.mp harm.continuousOn
  have cg : UpperSemicontinuousOn g (closedBall 0 r) := by
    simpa only [g,sub_eq_add_neg,Pi.add_def,Pi.neg_def] using
      ((usc.add ch.neg.continuousOn.upperSemicontinuousOn).add
        (cq.const_smul ε).continuousOn.upperSemicontinuousOn)
  have zero := mem_closedBall_self (x := (0:ℂ)) hr.le
  obtain ⟨y,hy,maxi⟩ := cg.exists_isMaxOn ⟨0,zero⟩ (isCompact_closedBall _ _)
  have mid : y ∈ ball 0 r := by
    apply lt_of_le_of_ne (mem_closedBall.mp hy)
    intro eq
    have ge : g 0 ≤ g y := maxi zero
    simp only [g,q,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,norm_zero,
      ← dist_zero_right y,eq] at ge
    linarith only [ge,edge y (mem_sphere.mpr eq),(lt_div_iff₀ d).mp small,hε]
  obtain ⟨s,hs,inside,mean⟩ := means y mid
  have inc : sphere y |s| ⊆ closedBall (0:ℂ) r := by
    rw [abs_of_pos hs]
    exact sphere_subset_closedBall.trans inside
  have i1 : CircleIntegrable f y s :=
    circleIntegrable_of_usc (usc.mono inc) (fun _ hz => bd _ (inc hz))
  have i2 : CircleIntegrable H y s := ch.continuousOn.circleIntegrable'
  have i3 : CircleIntegrable (ε • q) y s := (cq.const_smul _).continuousOn.circleIntegrable'
  have mh : circleAverage H y s = H y :=
    (harm.mono (subset_univ (closedBall y |s|))).circleAverage_eq
  have mmax := circleAverage_mono_on_of_le_circle (a := g y)
    ((i1.sub i2).add i3) (fun _ hz => maxi (inc hz))
  rw [circleAverage_add (i1.sub i2) i3, circleAverage_sub i1 i2, mh, circleAverage_smul,
    show circleAverage q y s = _ from circleAverage_norm_sq y s] at mmax
  simp only [g,q,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at mmax
  linarith only [mean,mmax,mul_pos hε (sq_pos_of_pos hs)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {Ω : Set E} {u w : E → ℝ} {A B : ℝ}

/-- Global disc inequalities on an open set follow from local ones. -/
theorem CircleSubmeanOn.of_local (usc : UpperSemicontinuousOn u Ω)
    (bd : ∀ x ∈ Ω, |u x| ≤ A)
    (loc : ∀ x ∈ Ω, ∃ O ∈ 𝓝 x, CircleSubmeanOn O u) : CircleSubmeanOn Ω u := by
  intro x v r hr inside
  let a (z : ℂ) := x + z • v
  have ca : Continuous a := continuous_const.add (continuous_id.smul continuous_const)
  have inc : MapsTo a (closedBall (0:ℂ) r) Ω := fun z hz => inside z hz
  let f := u ∘ a
  have center : u x = f 0 := by simp [f,a]
  change u x ≤ circleAverage f 0 r
  rw [center]
  refine disc_submean_of_local hr (usc.comp ca.continuousOn inc)
    (fun _ hz => bd _ (inc hz)) ?_
  intro y hy
  obtain ⟨O,ho,p⟩ := loc (a y) (inc (ball_subset_closedBall hy))
  obtain ⟨s,hs,sub⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem (isOpen_ball.mem_nhds hy) (ca.continuousAt.preimage_mem_nhds ho))
  refine ⟨s,hs,(sub.trans inter_subset_left).trans ball_subset_closedBall,?_⟩
  rw [← circleAverage_map_add_const]
  have eq : (fun z : ℂ => f (z+y)) = fun z => u (a y + z • v) := by
    funext z
    simp only [f,a,Function.comp_apply,add_comm z y,add_smul,add_assoc]
  rw [eq]
  apply p (a y) v s hs
  intro z hz
  have h : z+y ∈ closedBall y s := by
    simpa only [mem_closedBall,dist_eq_norm,add_sub_cancel_right,sub_zero] using hz
  simpa only [a,add_comm z y,add_smul,add_assoc] using (show a (z+y) ∈ O from (sub h).2)

/-- Bounded upper semicontinuous competitors admit pointwise maxima. -/
theorem CircleSubmeanOn.max_of_usc (p : CircleSubmeanOn Ω u) (q : CircleSubmeanOn Ω w)
    (usc : UpperSemicontinuousOn u Ω) (wsc : UpperSemicontinuousOn w Ω)
    (ub : ∀ x ∈ Ω, |u x| ≤ A) (wb : ∀ x ∈ Ω, |w x| ≤ B) :
    CircleSubmeanOn Ω (fun x => max (u x) (w x)) := by
  intro x v r hr inside
  let a (z : ℂ) := x + z • v
  have ca : Continuous a := continuous_const.add (continuous_id.smul continuous_const)
  have edge : MapsTo a (sphere (0:ℂ) |r|) Ω := by
    rw [abs_of_pos hr]
    exact fun _ hz => inside _ (sphere_subset_closedBall hz)
  have ig {g : E → ℝ} {C : ℝ} (cg : UpperSemicontinuousOn g Ω)
      (bg : ∀ z ∈ Ω, |g z| ≤ C) : CircleIntegrable (fun z => g (a z)) 0 r :=
    circleIntegrable_of_usc (cg.comp ca.continuousOn edge) (fun _ hz => bg _ (edge hz))
  have im : CircleIntegrable (fun z => max (u (a z)) (w (a z))) 0 r := by
    apply ig (C := max A B) (usc.sup wsc)
    intro z hz
    rcases le_total (u z) (w z) with h|h
    · rw [max_eq_right h]
      exact (wb z hz).trans (le_max_right _ _)
    · rw [max_eq_left h]
      exact (ub z hz).trans (le_max_left _ _)
  exact max_le ((p x v r hr inside).trans
    (circleAverage_mono (ig usc ub) im (fun _ _ => le_max_left _ _)))
    ((q x v r hr inside).trans
    (circleAverage_mono (ig wsc wb) im (fun _ _ => le_max_right _ _)))

end Kahler
