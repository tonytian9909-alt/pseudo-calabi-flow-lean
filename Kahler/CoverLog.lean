module

public import Kahler.CoverResolvent
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.NormNum

/-! # A logarithmic test near a compact subset

The scalar argument is regularized only below a positive threshold.
The resulting global test agrees with the logarithm on a neighborhood
of the compact set, so its Laplacian there is unchanged.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open Filter ComplexHessian
open PotentialChart (complexify)
open scoped Topology

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X]
  {a : ComplexCover ι κ X} (u : a.Potential) {v w : X → ℝ}

/-- Equality on a neighborhood suffices for both derivative slots. -/
theorem laplacian_congr {x : X} (h : v =ᶠ[𝓝 x] w) :
    u.laplacian v x = u.laplacian w x := by
  have t : Tendsto (a.e (a.index x)) (𝓝 (a.point x)) (𝓝 x) := by
    simpa only [a.point_eq] using ((a.e _).continuousAt (a.point_mem x)).tendsto
  have e : complexify (v ∘ a.e (a.index x)) =ᶠ[𝓝 (a.point x)]
      complexify (w ∘ a.e (a.index x)) :=
    (h.comp_tendsto t).mono fun _ eq => congrArg Complex.ofReal eq
  unfold laplacian chartLap
  rw [gram_congr _ _ e]

/-- The complex Laplacian and gradient have the same normalization. -/
theorem laplacian_exp (hv : a.Twice v) (x : X) :
    u.laplacian (fun y => Real.exp (v y)) x =
      Real.exp (v x) * (u.laplacian v x + (u.length v x)^2) := by
  let s := u.frame u x
  let z := u.pull u v x
  have he : a.Twice (fun y => Real.exp (v y)) := fun i => (hv i).exp
  have e : u.pull u (fun y => Real.exp (v y)) x = fun y => Complex.exp (z y) :=
    funext fun _ => Complex.ofReal_exp _
  have d := u.smooth_pull u (by norm_num) hv x
  have r : ∀ᶠ y in 𝓝 (0 : ι → ℂ), star (z y) = z y :=
    Eventually.of_forall fun _ => Complex.conj_ofReal _
  have j : s.lap (fun y => Complex.exp (z y)) =
      Real.exp (z 0).re * (s.lap z + u.gradEnergy v x) :=
    ScalarHessian.lap_exp s.X s.Y s.w d r
  rw [← u.frame_lap u he, e, j, show z 0 = (v x : ℂ) from u.pull_center _ _ _,
    Complex.ofReal_re, show s.lap z = _ from u.frame_lap u hv x, u.length_energy]

private theorem log_extension {δ : ℝ} (hδ : 0 < δ) :
    ∃ f : ℝ → ℝ, ContDiff ℝ 2 f ∧ ∀ r, δ ≤ r → f r = Real.log r := by
  let σ := fun r : ℝ => Real.smoothTransition (r / δ)
  let p := fun r : ℝ => σ r * r + (1 - σ r)
  have d : ContDiff ℝ 2 σ :=
    Real.smoothTransition.contDiff.comp (contDiff_id.div_const δ)
  have dp : ContDiff ℝ 2 p := (d.mul contDiff_id).add (contDiff_const.sub d)
  have pos (r : ℝ) : 0 < p r := by
    rcases le_or_gt r 0 with h|h
    · have hσ : σ r = 0 := Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg h hδ.le)
      simp [p, hσ]
    exact add_pos_of_pos_of_nonneg
      (mul_pos (Real.smoothTransition.pos_of_pos (div_pos h hδ)) h)
      (sub_nonneg.mpr (Real.smoothTransition.le_one _))
  refine ⟨_, dp.log (fun r => (pos r).ne'), ?_⟩
  intro r hr
  have hσ : σ r = 1 := Real.smoothTransition.one_of_one_le ((one_le_div hδ).mpr hr)
  simp [p, hσ]

/-- A global C² test for the local logarithmic identity in (4.19).
Only the test set needs to be compact. -/
theorem local_log {S : Set X} (hs : IsCompact S) (hv : a.Twice v) (hp : ∀ x ∈ S, 0 < v x) :
    ∃ g : X → ℝ, a.Twice g ∧ ∀ x ∈ S, g x = Real.log (v x) ∧
      u.laplacian g x + (u.length g x)^2 = u.laplacian v x / v x := by
  have c := a.continuous_test hv
  obtain ⟨m, hm, lower⟩ := hs.exists_forall_le' c.continuousOn hp
  obtain ⟨δ, hδ, hδm⟩ := exists_between hm
  obtain ⟨f, d, eq⟩ := log_extension hδ
  have hg : a.Twice (f ∘ v) := fun i => d.comp_contDiffOn (hv i)
  refine ⟨_, hg, ?_⟩
  intro x hx
  have near : ∀ᶠ y in 𝓝 x, δ < v y :=
    c.continuousAt.eventually (lt_mem_nhds (hδm.trans_le (lower x hx)))
  have e : (fun y => Real.exp ((f ∘ v) y)) =ᶠ[𝓝 x] v := by
    filter_upwards [near] with y hy
    rw [Function.comp_apply, eq _ hy.le, Real.exp_log (hδ.trans hy)]
  refine ⟨eq _ near.self_of_nhds.le, (eq_div_iff (hp x hx).ne').mpr ?_⟩
  rw [← u.laplacian_congr e, u.laplacian_exp hg, e.eq_of_nhds, mul_comm]

end Kahler.ComplexCover.Potential
