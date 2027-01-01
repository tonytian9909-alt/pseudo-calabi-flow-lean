module

public import Kahler.EuclideanSchauder
import Kahler.CauchyBounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.NormNum

/-! # The bounded classical class for comparing whole-space solutions -/
@[expose] public section
noncomputable section
namespace Kahler.Schauder
open Set Function

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {A : W → Hess W →L[ℝ] ℝ} {v w f : ℝ → W → ℝ}

/-- No spatial support, time modulus or derivative at time zero is required. -/
structure BoundedClassical (A : W → Hess W →L[ℝ] ℝ) (v f : ℝ → W → ℝ) : Prop where
  bounded : ∃ M : ℝ, ∀ t ∈ Icc (0:ℝ) 1, ∀ x, |v t x| ≤ M
  cont : ContinuousOn (uncurry v) (Icc 0 1 ×ˢ univ)
  initial : v 0 = 0
  spatial : ∀ t ∈ Ioc (0:ℝ) 1, ContDiff ℝ 2 (v t)
  equation : ∀ t ∈ Ioc (0:ℝ) 1, ∀ x, HasDerivWithinAt (fun s => v s x)
    (A x (fderiv ℝ (fderiv ℝ (v t)) x) + f t x) (Icc 0 1) t

theorem Cauchy.classical (p : Cauchy A v f) : BoundedClassical A v f := by
  obtain ⟨M,cap⟩ := p.bounded_derivatives
  exact ⟨⟨M,fun t ht x => (cap t ht x).1⟩,p.cont,p.initial,
    fun t ht => p.spatial t (Ioc_subset_Icc_self ht),
    fun t ht => p.equation t (Ioc_subset_Icc_self ht)⟩

theorem second_sub {g h : W → ℝ} (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h) (x : W) :
    fderiv ℝ (fderiv ℝ (g - h)) x =
      fderiv ℝ (fderiv ℝ g) x - fderiv ℝ (fderiv ℝ h) x := by
  have eq : fderiv ℝ (g-h) = fderiv ℝ g - fderiv ℝ h := funext fun y =>
    fderiv_sub (hg.differentiable (by norm_num) y) (hh.differentiable (by norm_num) y)
  rw [eq]
  exact fderiv_sub ((hg.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x)
    ((hh.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x)

theorem BoundedClassical.difference (p : BoundedClassical A v f) (q : BoundedClassical A w f) :
    BoundedClassical A (v-w) 0 := by
  obtain ⟨M,cap⟩ := p.bounded
  obtain ⟨N,cap'⟩ := q.bounded
  refine ⟨⟨M+N,fun t ht x => (abs_sub _ _).trans (add_le_add (cap t ht x) (cap' t ht x))⟩,
    p.cont.sub q.cont,?_,fun t ht => (p.spatial t ht).sub (q.spatial t ht),?_⟩
  · rw [Pi.sub_apply, p.initial, q.initial, sub_zero]
  · intro t ht x
    rw [Pi.sub_apply, second_sub (p.spatial t ht) (q.spatial t ht), (A x).map_sub,
      Pi.zero_apply, Pi.zero_apply, add_zero]
    have h := (p.equation t ht x).sub (q.equation t ht x)
    rw [add_sub_add_right_eq_sub] at h
    exact h

end Kahler.Schauder
