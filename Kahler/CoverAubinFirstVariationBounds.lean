module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Linarith

/-! # First variation from two supporting inequalities

The endpoint functionals only have to converge against *fixed*
increments of the path. Uniform boundedness then allows replacing
these increments with a varying slope. The result also applies to
a one-sided derivative at the initial time.
-/
@[expose] public section
noncomputable section
namespace Kahler.Aubin
open Filter Set
open scoped Topology

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {I : Set ℝ} {t : ℝ} {p : ℝ → F} {y : F} {M : ℝ → F →L[ℝ] ℝ}

theorem mean_slope_tendsto (dp : HasDerivWithinAt p y I t)
    (contract : ∀ r, ∀ z, ‖M r z‖ ≤ ‖z‖)
    (fixed : ∀ j ∈ I, ContinuousWithinAt (fun r => M r (p j - p t)) I t) :
    Tendsto (fun r => M r (slope p t r)) (𝓝[I \ {t}] t) (𝓝 (M t y)) := by
  let L := 𝓝[I \ {t}] t
  by_cases trivial : L = ⊥
  · rw [show 𝓝[I \ {t}] t = ⊥ from trivial]
    exact tendsto_bot
  have : L.NeBot := ⟨trivial⟩
  have lip (r) (f g : F) : dist (M r f) (M r g) ≤ dist f g := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact contract _ _
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have small : ∀ᶠ r in L, dist (slope p t r) y < ε / 4 :=
    Metric.tendsto_nhds.mp (hasDerivWithinAt_iff_tendsto_slope.mp dp) _ (by linarith)
  have near : ∀ᶠ r in L, r ∈ I := Filter.mem_of_superset self_mem_nhdsWithin sdiff_subset
  obtain ⟨j, hj, sj⟩ := (near.and small).exists
  have test : Tendsto (fun r => M r (slope p t j)) L (𝓝 (M t (slope p t j))) := by
    simp_rw [slope_def_module, map_smul]
    exact ((fixed j hj).tendsto.const_smul _).mono_left (nhdsWithin_mono _ sdiff_subset)
  filter_upwards [small, Metric.tendsto_nhds.mp test (ε / 4) (by linarith)] with r sr e
  refine (dist_triangle4 _ (M r (slope p t j)) (M t (slope p t j)) _).trans_lt ?_
  have a := (lip r (slope p t r) (slope p t j)).trans (dist_triangle _ y _)
  rw [dist_comm y] at a
  linarith only [e, sr, sj, a, lip t (slope p t j) y]

theorem first_of_bounds {E : ℝ → ℝ} (dp : HasDerivWithinAt p y I t)
    (contract : ∀ r, ∀ z, ‖M r z‖ ≤ ‖z‖)
    (fixed : ∀ j ∈ I, ContinuousWithinAt (fun r => M r (p j - p t)) I t)
    (bounds : ∀ r ∈ I,
      M r (p r - p t) ≤ E r - E t ∧ E r - E t ≤ M t (p r - p t)) :
    HasDerivWithinAt E (M t y) I t := by
  have a := mean_slope_tendsto dp contract fixed
  have b := ((M t).continuous.tendsto y).comp (hasDerivWithinAt_iff_tendsto_slope.mp dp)
  have lo := a.min b
  have hi := a.max b
  rw [min_self] at lo
  rw [max_self] at hi
  have sandwich : ∀ᶠ r in 𝓝[I \ {t}] t,
      min (M r (slope p t r)) (M t (slope p t r)) ≤ slope E t r ∧
      slope E t r ≤ max (M r (slope p t r)) (M t (slope p t r)) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    obtain ⟨h₁, h₂⟩ := bounds _ hr.1
    simp only [slope_def_module, map_smul, smul_eq_mul, min_le_iff, le_max_iff]
    rcases le_total 0 (r - t)⁻¹ with h | h
    · exact ⟨.inl (mul_le_mul_of_nonneg_left h₁ h), .inr (mul_le_mul_of_nonneg_left h₂ h)⟩
    · exact ⟨.inr (mul_le_mul_of_nonpos_left h₂ h), .inl (mul_le_mul_of_nonpos_left h₁ h)⟩
  exact hasDerivWithinAt_iff_tendsto_slope.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi (sandwich.mono fun _ e => e.1)
      (sandwich.mono fun _ e => e.2))

end Kahler.Aubin
