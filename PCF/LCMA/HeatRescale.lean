module

public import PCF.LCMA.HeatEquation
public import Kahler.HeatPath
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-! # Rescaling the Riemannian heat equation

The unscaled heat path has generator 2Δₖ in complex coordinates.
Evaluating it at sτ/2 gives generator sΔₖ, including at the right
endpoint of the averaging interval. At τ = 0 we use only continuity.
-/
@[expose] public section
namespace PCF.LCMA.HeatEquation
open Kahler Set

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X]
  {a : ComplexCover ι κ X} {P Q : ℝ → Markov X} {k : a.Potential} {s : ℝ}

theorem rescale (hs : 0 < s) (init : ∀ f, (P 0).op f = f)
    (heat : ∀ f, k.HeatPath (fun t => (P t).op f))
    (eq : ∀ τ, Q τ = P (s / 2 * τ)) : HeatEquation Q k s := by
  rw [show Q = (fun τ => P (s / 2 * τ)) from funext eq]
  have hp := half_pos hs
  have scale : Continuous (fun p : ℝ × X => (s / 2 * p.1, p.2)) :=
    (continuous_const.mul continuous_fst).prodMk continuous_snd
  constructor
  · intro f
    rw [mul_zero, init]
  · intro f _
    have h := (heat f).cont.comp (s := Icc (0 : ℝ) 1 ×ˢ (univ : Set X))
      scale.continuousOn fun _ h => ⟨mul_nonneg hp.le h.1.1, h.2⟩
    exact h
  · exact fun f _ _ ht => (heat f).space _ (mul_pos hp ht.1)
  · intro f _
    have h := (heat f).laplace.comp (s := Ioo (0 : ℝ) 1 ×ˢ (univ : Set X))
      scale.continuousOn fun _ h => ⟨mul_pos hp h.1.1, h.2⟩
    exact h
  intro f _ t ht x
  have d : HasDerivAt (fun τ => s / 2 * τ) (s / 2) t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul (s / 2)
  have time := ((heat f).time (s / 2 * t) (mul_pos hp ht.1) x).comp t
    (h := fun τ => s / 2 * τ) d
  rw [show ∀ z : ℝ, 2 * z * (s / 2) = s * z from fun z => by ring] at time
  exact time.hasDerivWithinAt

theorem of_laplacian_eq (h : HeatEquation Q k s) {u : a.Potential}
    (e : u.laplacian = k.laplacian) : HeatEquation Q u s := by
  refine ⟨h.initial, h.cont, h.space, ?_, ?_⟩
  · rw [e]
    exact h.laplace
  · rw [e]
    exact h.time

end PCF.LCMA.HeatEquation
