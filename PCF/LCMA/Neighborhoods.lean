module

public import PCF.LCMA.Cover
import Mathlib.Tactic.Linarith

/-! # Oscillation at a fixed resolvent time and variable spatial scales

The recurrence only uses comparisons within one neighbourhood. Its
supremum is taken over centres and pairs of points at the given scale.
No regularity of the neighbourhoods as a function of the scale is needed.
-/
@[expose] public section
namespace PCF.LCMA

variable {X : Type*} [MetricSpace X] [Nonempty X]

/-- Derive (5.8) from the interior loss and ball inclusion. The source
is measured at time t. The error coefficient uses the smaller scale a*r. -/
theorem decay_of_neighborhoods {u v : X → ℝ} {t : ℝ} (s : ScaleParameters)
    (I D : ℝ → X → Set X)
    (close : ∀ r, 0 < r → r ≤ s.r₀ → ∀ x y, dist x y ≤ s.b * r ^ s.κ → y ∈ I r x)
    (nested : ∀ r, 0 < r → r ≤ s.r₀ → ∀ x, D (s.a*r) x ⊆ I r x)
    (interior : ∀ E : ℝ, 0 ≤ E → (∀ x, |u x - v x| ≤ E) →
      ∀ r, 0 < r → r ≤ s.r₀ → ∀ p : X, ∀ O : ℝ,
        (∀ x ∈ D r p, ∀ y ∈ D r p, |v x - v y| ≤ O) →
        ∀ x ∈ I r p, ∀ y ∈ I r p, |v x - v y| ≤ s.θ * O + s.C * r * (t⁻¹ * E)) :
    Decay s t u v := by
  intro M E bound he error
  let values (r : ℝ) : Set ℝ :=
    {z | ∃ p, ∃ x ∈ I r p, ∃ y ∈ I r p, z = |v x - v y|}
  have center (r) (hr : 0 < r) (hr₀ : r ≤ s.r₀) (p : X) : p ∈ I r p :=
    close r hr hr₀ p p ((dist_self _).le.trans
      (mul_nonneg s.b_pos.le (Real.rpow_nonneg hr.le _)))
  have ne (r) (hr : 0 < r) (hr₀ : r ≤ s.r₀) : (values r).Nonempty := by
    obtain ⟨p⟩ := ‹Nonempty X›
    exact ⟨_,p,p,center r hr hr₀ p,p,center r hr hr₀ p,rfl⟩
  have cap (r) : 2 * M ∈ upperBounds (values r) := by
    rintro z ⟨p,x,_,y,_,rfl⟩
    exact (abs_sub _ _).trans ((add_le_add (bound x) (bound y)).trans_eq (two_mul M).symm)
  have pair (r p x) (hx : x ∈ I r p) (y) (hy : y ∈ I r p) : |v x - v y| ≤ sSup (values r) :=
    le_csSup ⟨_,cap r⟩ ⟨p,x,hx,y,hy,rfl⟩
  refine ⟨fun r => sSup (values r), ⟨?_,?_⟩,?_⟩
  · intro r lo hi
    exact csSup_le (ne r ((mul_pos s.a_pos s.r_pos).trans lo) hi) (cap r)
  · intro r hr hi
    have pos := mul_pos s.a_pos hr
    have le := (mul_le_of_le_one_left hr.le s.a_lt.le).trans hi
    apply csSup_le (ne _ pos le)
    rintro z ⟨p,x,hx,y,hy,rfl⟩
    exact interior E he error _ pos le p _
      (fun z hz w hw => pair r p z (nested r hr hi p hz) w (nested r hr hi p hw)) x hx y hy
  · intro r hr hi x y h
    exact pair r x x (center r hr hi x) y (close r hr hi x y h)

end PCF.LCMA
