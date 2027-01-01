module

public import Kahler.PathDistance.LocalMabuchiMetric

/-! # Cutting a smooth Mabuchi path at an arbitrary time

Affine clocks give global smooth competitors on each subinterval. The
change of variables is valid even when one of the two intervals collapses.
Continuity of the moving probability speed justifies addition of lengths.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Form
open MeasureTheory Set TimeIntegral
open scoped ContDiff Manifold

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] {φ : ℝ → X → ℝ}

section
variable [TopologicalSpace X] {a : ComplexCover ι κ X} {G : a.Form}

/-- An arbitrary smooth clock is allowed because the path stays positive
for every real time. -/
theorem SmoothPath.reparam (p : G.SmoothPath φ) {ρ : ℝ → ℝ} (reg : ContDiff ℝ ∞ ρ) :
    G.SmoothPath (φ ∘ ρ) := by
  let := a.realAtlas
  exact ⟨p.smooth.comp ((reg.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd),
    fun t => p.positive (ρ t)⟩

variable [MeasurableSpace X]

def pathSpeedL2 (G : a.Form) (φ : ℝ → X → ℝ) (t : ℝ) :=
  Real.sqrt (G.meanAt (φ t) (fun x => speed φ t x ^ 2))

namespace SmoothPath
variable (p : G.SmoothPath φ)
include p

theorem pathSpeedL2_reparam {ρ : ℝ → ℝ} {t d : ℝ} (der : HasDerivAt ρ d t) :
    G.pathSpeedL2 (φ ∘ ρ) t = |d| * G.pathSpeedL2 φ (ρ t) := by
  have vel (x : X) : speed (φ ∘ ρ) t x = d * speed φ (ρ t) x := by
    rw [mul_comm]
    exact (((p.velocity _).2 x).comp t der).deriv
  simp only [pathSpeedL2,meanAt,vel,mul_pow,Function.comp_apply,integral_const_mul,
    mul_div_assoc,Real.sqrt_mul (sq_nonneg d),Real.sqrt_sq_eq_abs]

theorem lengthL2_affine {l r : ℝ} (le : l ≤ r) :
    G.lengthL2 (φ ∘ fun t => (r-l)*t+l) = ∫ t in l..r, G.pathSpeedL2 φ t := by
  calc
    _ = ∫ t in (0:ℝ)..1, (r-l) * G.pathSpeedL2 φ ((r-l)*t+l) := by
      apply intervalIntegral.integral_congr
      intro t _
      have d : HasDerivAt (fun t : ℝ => (r-l)*t+l) (r-l) t := by
        simpa only [mul_one] using (((hasDerivAt_id' t).const_mul (r-l)).add_const l)
      exact (p.pathSpeedL2_reparam d).trans (by rw [abs_of_nonneg (sub_nonneg.mpr le)])
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,← smul_eq_mul,
        intervalIntegral.smul_integral_comp_mul_add]
      simp

/-- The ambient distance between any two ordered times is bounded by
the integral of the speed on that subinterval. -/
theorem distanceL2_le_integral {l r : ℝ} (le : l ≤ r) :
    G.distanceL2 (φ l) (φ r) ≤ ∫ t in l..r, G.pathSpeedL2 φ t := by
  have reg : ContDiff ℝ ∞ (fun t : ℝ => (r-l)*t+l) :=
    (contDiff_const.mul contDiff_id).add contDiff_const
  exact G.distanceL2Within_le (S := univ) ⟨_,p.reparam reg,fun _ => mem_univ _,
    by simp,by simp,p.lengthL2_affine le⟩

end SmoothPath
end

namespace LocallyKahler
variable [Fintype κ] [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
  [BorelSpace X] [Nonempty X] {a : ComplexCover ι κ X} {G : a.Form}
  (h : G.LocallyKahler) (p : G.SmoothPath φ)
include h p

theorem continuous_pathSpeedL2 : Continuous (G.pathSpeedL2 φ) := by
  have q := h.smoothPath_iff.mpr p
  obtain ⟨u,rep⟩ := q.represents
  have joint := h.atlas.time_regular (φ := φ) (I := univ) fun i => by
    rw [interior_univ]
    exact (q.charts i).of_le (by simp)
  rw [interior_univ] at joint
  let μ := (MeasureTheory.volume : Measure (ι → ℂ))
  have cont := h.potential.continuous_integral_of_joint μ (D := univ) (fun t _ => rep t)
    (fun i => (q.charts i).of_le (by simp)) (f := fun t x => speed φ t x ^ 2)
    ((joint.2.1.pow 2).congr fun _ _ => rfl)
  apply continuousOn_univ.mp
  refine cont.sqrt.congr fun t _ => ?_
  dsimp only [pathSpeedL2]
  rw [← h.meanAt_eq (p.smoothPotential t),(rep t).meanAt_eq μ]

theorem distanceL2_add_le_lengthL2 {t : ℝ} (ht : t ∈ Icc 0 1) :
    G.distanceL2 (φ 0) (φ t) + G.distanceL2 (φ t) (φ 1) ≤ G.lengthL2 φ := by
  have cont := h.continuous_pathSpeedL2 p
  exact (add_le_add (p.distanceL2_le_integral ht.1) (p.distanceL2_le_integral ht.2)).trans_eq
    (intervalIntegral.integral_add_adjacent_intervals
      (cont.intervalIntegrable _ _) (cont.intervalIntegrable _ _))

end LocallyKahler
end Kahler.ComplexCover.Form
