module

public import Kahler.Pluripotential.CirclePSH
import Kahler.HarmonicTrace
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Tactic.Linarith

/-! # Harmonic comparison implies the disc submean inequality

Approximate the boundary trace by an entire harmonic function, then
raise it by the approximation error. The mean value property identifies
the value at the center. Continuity on the boundary alone suffices for
this implication.
-/
@[expose] public section
namespace Kahler
open Metric Set InnerProductSpace Real

/-- For the center inequality it suffices to compare with harmonic
majorants defined on the whole plane. -/
theorem disc_compare_submean {f : ℂ → ℝ} {r : ℝ} (hr : 0 < r)
    (cf : ContinuousOn f (sphere 0 r))
    (cmp : ∀ H : ℂ → ℝ, HarmonicOnNhd H univ →
      (∀ z ∈ sphere 0 r, f z ≤ H z) → f 0 ≤ H 0) :
    f 0 ≤ circleAverage f 0 r := by
  let b : C(sphere (0 : ℂ) r,ℝ) := ⟨_,continuousOn_iff_continuous_domRestrict.mp cf⟩
  refine le_of_forall_pos_le_add fun ε he => ?_
  obtain ⟨g,hg,near⟩ := exists_harmonic_approximation hr b (half_pos he)
  have close (z) (hz : z ∈ sphere 0 r) : |g z - f z| ≤ ε/2 := near ⟨z,hz⟩
  have center : f 0 ≤ g 0 + ε/2 := by
    apply cmp (fun z => g z + ε/2) (hg.add (harmonicOnNhd_const _))
    intro z hz
    linarith only [(abs_le.mp (close z hz)).1]
  have cg := hg.continuousOn.mono (subset_univ (sphere 0 |r|))
  have c : ContinuousOn f (sphere 0 |r|) := by rwa [abs_of_pos hr]
  have upper := circleAverage_mono_on_of_le_circle (a := ε/2) (R := r) (c := 0)
    ((cg.sub c).circleIntegrable') (fun z hz =>
      (abs_le.mp (close z (by rwa [abs_of_pos hr] at hz))).2)
  have mean : circleAverage g 0 r = g 0 :=
    (hg.mono (subset_univ (closedBall 0 |r|))).circleAverage_eq
  rw [circleAverage_sub cg.circleIntegrable' c.circleIntegrable',mean] at upper
  linarith only [center,upper]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E} {f : E → ℝ}

/-- Every closed affine disc lying in U satisfies the center inequality.
The zero direction follows from the circle average of a constant. -/
theorem ContinuousPSHOn.circleSubmean (p : ContinuousPSHOn U f) : CircleSubmeanOn U f := by
  intro x v r hr inside
  by_cases hv : v = 0
  · simp [hv,circleAverage_const]
  have c : ContinuousOn (fun z : ℂ => f (x + z • v)) (closedBall 0 r) :=
    p.cont.comp' (continuousOn_const.add (continuousOn_id.smul continuousOn_const)) inside
  have sub := disc_compare_submean hr (c.mono sphere_subset_closedBall) fun H hH edge =>
    p.compare x v hv r hr inside H (hH.continuousOn.mono (subset_univ _))
      (hH.mono (subset_univ _)) edge 0 (mem_ball_self hr)
  simpa only [zero_smul,add_zero] using sub

/-- The two local formulations agree on arbitrary subsets. -/
theorem continuousPSHOn_iff_circleSubmean :
    ContinuousPSHOn U f ↔ ContinuousOn f U ∧ CircleSubmeanOn U f :=
  ⟨fun p => ⟨p.cont,p.circleSubmean⟩,fun p => p.2.psh p.1⟩

end Kahler
