module

public import PCF.CkAlphaEstimate.HigherVelocityLog
public import PCF.CkAlphaEstimate.SchauderBootstrap
import Kahler.DirectionalNorm
import Mathlib.Tactic.Linarith

/-! # Interior control of the full normalized velocity

The parabolic bootstrap leaves radius 3/2 for the total potential.
The extra elliptic estimate leaves radius 5/4 for the pressure, so
the velocity is smooth even at the boundary of the unit ball.
-/
@[expose] public section
noncomputable section
namespace PCF.ParabolicTheory.Higher
open Kahler Spatial Set Metric
open scoped ContDiff

variable {n : ℕ} {α : ℝ} (ell : Elliptic n α) (par : Parabolic n α) (ha : 0 < α)
  (R : Range n) (K D m L ε : ℝ) (hL : 0 < L) (he : 0 < ε)
include ell par ha hL he

/-- Bounds for the potential and the signed pressure at a common
positive time, uniformly in the left endpoint of the time interval. -/
theorem interior_fields (k : ℕ) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ s T : ℝ, T - s ≤ L → ∀ u p : ℝ → Scalar n,
      Classical R (ball 0 2) (Ioo s T) m u p →
      (∀ t ∈ Ioo s T, ∀ x ∈ ball 0 2, |p t x| ≤ D) →
      (∀ t ∈ Ioo s T, Bound α (ball 0 2) K 2 (u t)) →
      ∀ t ∈ Ico (s+ε) T, Bound α (ball 0 (3/2)) A (k+2) (u t) ∧
        Bound α (ball 0 (5/4)) B (k+1) (p t) := by
  obtain ⟨A,hA,pot⟩ := bootstrap ell par ha R K D m 2 L hL k (3/2) ε
    (by norm_num) (by norm_num) he
  obtain ⟨B,hB,pressure⟩ := ell R k A D m (5/4) (3/2) (by norm_num) (by norm_num)
  refine ⟨A,B,hA,hB,fun s T hT u p flow hp hu t ht => ?_⟩
  have sub : ball (0 : Point n) (3/2) ⊆ ball 0 2 := ball_subset_ball (by norm_num)
  have it : t ∈ Ioo s T := ⟨(lt_add_of_pos_right s he).trans_le ht.1,ht.2⟩
  have b := pot s T hT u p flow hp hu t ht
  exact ⟨b,pressure _ _ ((flow.slice t it).mono sub) b
    (fun x hx => flow.pressure _ it x (sub hx))
    (fun x hx => hp _ it x (sub hx)) (fun x hx => flow.poisson _ it x (sub hx))⟩

/-- A scalar normalization only enters the zeroth order estimate. -/
theorem interior_velocity (M : ℝ) (hM : 0 ≤ M) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s T : ℝ, T - s ≤ L → ∀ u p : ℝ → Scalar n,
      Classical R (ball 0 2) (Ioo s T) m u p →
      (∀ t ∈ Ioo s T, ∀ x ∈ ball 0 2, |p t x| ≤ D) →
      (∀ t ∈ Ioo s T, Bound α (ball 0 2) K 2 (u t)) →
      ∀ t ∈ Ico (s+ε) T, ∀ c : ℝ, |c| ≤ M →
      let V := fun x => (localLog (u t) + p t) x + c
      ∀ x ∈ closedBall (0 : Point n) 1, ContDiffAt ℝ ∞ V x ∧
        ∀ j ≤ k, ‖iteratedFDeriv ℝ j V x‖ ≤ C := by
  obtain ⟨A,B,_,_,fields⟩ := interior_fields ell par ha R K D m L ε hL he k
  obtain ⟨C,hC,log⟩ := log_bound R A k
  refine ⟨C + max B 0 + M, by positivity,fun s T hT u p flow hp hu t ht c hc x hx => ?_⟩
  have it : t ∈ Ioo s T := ⟨(lt_add_of_pos_right s he).trans_le ht.1,ht.2⟩
  have inside : x ∈ ball (0 : Point n) (5/4) :=
    closedBall_subset_ball (by norm_num) hx
  have h := fields s T hT u p flow hp hu t ht
  have reg := flow.spatial_smooth ell par ha hp hu (by norm_num : (0:ℝ) < 3/2)
    (by norm_num) it
  have sl := (flow.slice _ it).mono (ball_subset_ball (by norm_num : (3:ℝ)/2 ≤ 2))
  obtain ⟨logreg,logbound⟩ := log isOpen_ball sl h.1
    (fun _ hy => reg.contDiffAt (isOpen_ball.mem_nhds hy)) x
    (closedBall_subset_ball (by norm_num) hx)
  have pressure : ContDiffOn ℝ ∞ (p t) (ball 0 (5/4)) := by
    refine contDiffOn_infty.mpr fun j => ?_
    obtain ⟨_,_,_,nn,b⟩ := interior_fields ell par ha R K D m L ε hL he j
    exact ((b s T hT u p flow hp hu t ht).2.contDiffOn isOpen_ball (convex_ball _ _)
      ha nn).of_le (by exact_mod_cast Nat.le_succ j)
  have preg := pressure.contDiffAt (isOpen_ball.mem_nhds inside)
  refine ⟨(logreg.add preg).add contDiffAt_const,fun j hj => ?_⟩
  have base : ‖iteratedFDeriv ℝ j (localLog (u t) + p t) x‖ ≤ C + max B 0 := by
    rw [iteratedFDeriv_add_apply (logreg.of_le (by simp)) (preg.of_le (by simp))]
    exact (norm_add_le _ _).trans (add_le_add (logbound j hj)
      ((h.2.iterated isOpen_ball (fun _ hy => pressure.contDiffAt (isOpen_ball.mem_nhds hy))
        (hj.trans (Nat.le_succ k)) inside).trans (le_max_left _ _)))
  cases j with
  | zero =>
    rw [norm_iteratedFDeriv_zero] at base ⊢
    exact (norm_add_le _ _).trans (add_le_add base hc)
  | succ j =>
    rw [iteratedFDeriv_add_const_apply (Nat.succ_pos j)]
    exact base.trans (le_add_of_nonneg_right hM)

end PCF.ParabolicTheory.Higher
