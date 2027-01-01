module

public import PCF.CkAlphaEstimate.HigherVelocityLocal
public import PCF.CkAlphaEstimate.TranslatedWindows
public import Kahler.MetricBallNorm
import Mathlib.Tactic.Linarith

/-! # Velocity estimates with a bounded spatially constant term -/
@[expose] public section
namespace PCF.ParabolicTheory.Higher
open Kahler Spatial ContinuationEstimates Metric Set Filter
open scoped ContDiff Topology

variable {H X κ : Type*} {d : Equation H X} {a : Norms H d.n}
  {size : ℕ → H → ℝ} {e : H → ℝ}

/-- The spatially constant term can depend on the time slice. The
estimates are uniform even when the scalar field is only identified
on the open coordinate balls of radius two. -/
theorem Patches.velocity (w : Patches κ d a size e) (s : Spectrum d a e)
    (ell : Elliptic d.n a.α) (par : Parabolic d.n a.α)
    (B A L ε M : ℝ) (hl : 0 < L) (he : 0 < ε) (hm : 0 ≤ M) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ φ I, d.solution φ I → ∀ r, Ico r (r+L) ⊆ I →
      (∀ t ∈ Ico r (r+L), ∀ x, |d.F (φ t) x| ≤ B) →
      (∀ t ∈ Ico r (r+L), a.potential a.α (φ t) ≤ A) →
      ∀ t ∈ Ico (r+ε) (r+L), ∀ c : ℝ, |c| ≤ M → ∀ v : κ → Scalar d.n,
        (∀ i, ∀ x ∈ ball 0 2, v i x = (localLog (w.u (φ t) i) + w.p (φ t) i) x + c) →
        OnBalls v ∧ ballNorm v k ≤ C := by
  obtain ⟨E,det⟩ := s.determinant B A
  obtain ⟨R,frame⟩ := w.frame E
  obtain ⟨K,init⟩ := w.c2 A
  obtain ⟨D,pressure⟩ := w.pressure B A
  obtain ⟨C,hc,step⟩ := interior_velocity ell par a.α_pos R K D w.m L ε hl he M hm k
  refine ⟨C,hc,?_⟩
  intro φ I sol r sub hf hu t ht c hc' v eq
  have inside : Ioo r (r+L) ⊆ interior I :=
    interior_maximal (Ioo_subset_Ico_self.trans sub) isOpen_Ioo
  have est (i : κ) (x : Point d.n) (hx : x ∈ closedBall 0 1) :
      ContDiffAt ℝ ∞ (v i) x ∧ ∀ j ≤ k, ‖iteratedFDeriv ℝ j (v i) x‖ ≤ C := by
    have geometry (z : ℝ) (hz : z ∈ Ioo r (r+L)) :=
      frame (φ z) (det _ (hf z (Ioo_subset_Ico_self hz)) (hu z (Ioo_subset_Ico_self hz))) i
    obtain ⟨sm,bound⟩ := step r (r+L) (by linarith) _ _ (w.flow φ I sol R _ inside i geometry)
      (fun z hz => pressure φ I sol z (inside hz) (hf z (Ioo_subset_Ico_self hz))
        (hu z (Ioo_subset_Ico_self hz)) i)
      (fun z hz => init _ (hu z (Ioo_subset_Ico_self hz)) i) t ht c hc' x hx
    have germ : v i =ᶠ[𝓝 x] fun y => (localLog (w.u (φ t) i) + w.p (φ t) i) y + c :=
      Eventually.mono (isOpen_ball.mem_nhds (closedBall_subset_ball one_lt_two hx)) (eq i)
    refine ⟨sm.congr_of_eventuallyEq germ,fun j hj => ?_⟩
    rw [(germ.iteratedFDeriv ℝ j).eq_of_nhds]
    exact bound j hj
  exact ⟨fun i x hx => (est i x hx).1,ballNorm_le hc fun i j hj x hx =>
    (est i x (ball_subset_closedBall hx)).2 j hj⟩

end PCF.ParabolicTheory.Higher
