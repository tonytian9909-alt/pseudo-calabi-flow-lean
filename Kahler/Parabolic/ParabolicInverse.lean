module

public import Kahler.Parabolic.FrozenEstimate
public import Kahler.Superposition
public import Kahler.SmoothBranch
import Mathlib.Tactic.Abel

/-! # The inverse of the residual in reference heat coordinates -/
@[expose] public section
noncomputable section
namespace Kahler.Parabolic
open Function Set TimePath

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ι D : E →L[ℝ] F} {T L C : ℝ}
  {W : ℝ → E →L[ℝ] F}

theorem residual_bijective (c : WellPosed ι W 0 T)
    (h : Heat ι D L C) (ht : 0 < T) (hl : T ≤ L)
    (R : (TimePath T F × E) →L[ℝ] TimePath T E)
    (sol : ∀ z, Solves ι D T z.2 (read z.1) (read (R z)))
    (B : TimePath T E →L[ℝ] TimePath T F)
    (ev : ∀ v t, B v t = W t (v t) - D (v t)) :
    Bijective (fun z : TimePath T F × E => (z.1 - B (R z), z.2)) := by
  have eq (z : TimePath T F × E) :
      Strong ι W (read (z.1 - B (R z))) (read (R z)) (Icc 0 T) := by
    refine ⟨(sol z).cont, fun t ts => ?_⟩
    convert (sol z).deriv t ts using 1
    simp only [at_mem _ ts, sub_apply, ev]
    abel
  constructor
  · intro x y e
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
    have hx := eq x
    rw [e₁] at hx
    obtain ⟨_,_,_,uniq⟩ := c y.2 _ (cont (y.1 - B (R y)))
    have r := TimePath.ext ((uniq _ ((sol x).initial.trans e₂) hx).symm.trans
      (uniq _ (sol y).initial (eq y)))
    rw [r] at e₁
    exact Prod.ext (sub_left_inj.mp e₁) e₂
  · intro y
    obtain ⟨u,ua,hu,_⟩ := c y.2 _ (cont y.1)
    let v := pack hu.cont
    let z := (y.1 + B v, y.2)
    have hv : Solves ι D T y.2 (read z.1) u := by
      refine ⟨hu.cont,ua,cont _,fun t ts => ?_⟩
      convert hu.deriv t ts using 1
      simp only [z, at_mem _ ts, add_apply, ev]
      change D (u t) + (y.1 ⟨t,ts⟩ + (W t (u t) - D (u t))) = _
      abel
    have r : R z = v := TimePath.ext
      ((h.unique ht hl (sol z) hv).trans (restrict_eq hu.cont))
    refine ⟨z, Prod.ext ?_ rfl⟩
    change y.1 + B v - B (R z) = _
    rw [r, add_sub_cancel_right]

end Kahler.Parabolic
