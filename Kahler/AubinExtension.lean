module

public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Topology.MetricSpace.Lipschitz

/-! # Extending energy inequalities from a dense set

Contractive supporting functionals make the energy 1-Lipschitz in the
observed values of the potential. The observations need not separate
points. When passing to the closure, a fixed increment and a norm error
suffice, so continuity of the functionals in operator norm is unnecessary.
-/
@[expose] public section
namespace Kahler.Aubin
open Set

variable {E F : Type*} {D U : Set E} {p : E → F} {e : E → ℝ}

/-- An energy controlled by distances of observations factors on D
through a 1-Lipschitz function on the whole observation space. -/
theorem lipschitz_factor [PseudoMetricSpace F]
    (h : ∀ x ∈ D, ∀ y ∈ D, e y - e x ≤ dist (p y) (p x)) :
    ∃ g : F → ℝ, LipschitzWith 1 g ∧ EqOn (g ∘ p) e D := by
  let q : D → F := fun x => p x
  let w : D → ℝ := fun x => e x
  have le (x y : D) : w x ≤ w y + dist (q x) (q y) :=
    sub_le_iff_le_add'.mp (h y y.property x x.property)
  have fac : w.FactorsThrough q := by
    intro x y hxy
    exact le_antisymm (by simpa only [hxy, dist_self, add_zero] using le x y)
      (by simpa only [hxy, dist_self, add_zero] using le y x)
  have lip : LipschitzOnWith 1 (Function.extend q w 0) (range q) := by
    apply LipschitzOnWith.of_le_add
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    rw [fac.extend_apply, fac.extend_apply]
    exact le x y
  obtain ⟨g, hg, eq⟩ := lip.extend_real
  refine ⟨g, hg, fun x hx => ?_⟩
  exact (eq (mem_range_self (f := q) ⟨x, hx⟩)).symm.trans (fac.extend_apply 0 ⟨x, hx⟩)

variable [TopologicalSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {L : E → F →L[ℝ] ℝ}

/-- A single upper supporting inequality suffices, since interchanging
the endpoints also yields the lower inequality. -/
theorem extend_of_upper (sub : D ⊆ U) (dense : U ⊆ closure D)
    (cp : ContinuousOn p U) (cl : ∀ f : F, ContinuousOn (fun x => L x f) U)
    (bound : ∀ x ∈ D, ∀ f, ‖L x f‖ ≤ ‖f‖)
    (upper : ∀ x ∈ D, ∀ y ∈ D, e y - e x ≤ L x (p y - p x)) :
    ∃ E₀ : E → ℝ, EqOn E₀ e D ∧ ContinuousOn E₀ U ∧
      (∀ x ∈ U, ∀ f, ‖L x f‖ ≤ ‖f‖) ∧
      (∀ x ∈ U, ∀ y ∈ U, L y (p y - p x) ≤ E₀ y - E₀ x ∧
        E₀ y - E₀ x ≤ L x (p y - p x)) := by
  have le (x : E) (hx : x ∈ D) (f : F) : L x f ≤ ‖f‖ :=
    (le_abs_self _).trans (bound _ hx f)
  have control (x : E) (hx : x ∈ D) (y : E) (hy : y ∈ D) :
      e y - e x ≤ dist (p y) (p x) := by
    rw [dist_eq_norm]
    exact (upper _ hx _ hy).trans (le _ hx _)
  obtain ⟨g, lip, eq⟩ := lipschitz_factor control
  let E₀ := g ∘ p
  have ce : ContinuousOn E₀ U := lip.continuous.comp_continuousOn cp
  refine ⟨E₀, eq, ce, ?_, ?_⟩
  · intro x hx f
    exact ContinuousWithinAt.closure_le (dense hx) ((cl f x hx).mono sub).norm
      continuousWithinAt_const (fun y hy => bound _ hy f)
  have fixed (z : E) (hz : z ∈ D) (y : E) (hy : y ∈ U) :
      E₀ y - E₀ z ≤ L z (p y - p z) := by
    apply ContinuousWithinAt.closure_le (dense hy)
      (((ce y hy).mono sub).sub continuousWithinAt_const)
      ((L z).continuous.continuousAt.comp_continuousWithinAt
        (((cp y hy).mono sub).sub continuousWithinAt_const))
    intro w hw
    change E₀ w - E₀ z ≤ L z (p w - p z)
    exact (congrArg₂ (· - ·) (eq hw) (eq hz)).trans_le (upper _ hz _ hw)
  have support (x : E) (hx : x ∈ U) (y : E) (hy : y ∈ U) :
      E₀ y - E₀ x ≤ L x (p y - p x) := by
    -- Freeze the increment p y - p x as the supporting point z approaches x.
    have est (z : E) (hz : z ∈ D) :
        E₀ y - E₀ z ≤ L z (p y - p x) + ‖p x - p z‖ := by
      refine (fixed _ hz _ hy).trans ?_
      rw [← sub_add_sub_cancel (p y) (p x) (p z), map_add]
      exact add_le_add le_rfl (le _ hz _)
    have lim := ContinuousWithinAt.closure_le (dense hx)
      (continuousWithinAt_const.sub ((ce x hx).mono sub))
      (((cl (p y - p x) x hx).mono sub).add
        (continuousWithinAt_const.sub ((cp x hx).mono sub)).norm) est
    simpa only [Pi.sub_apply, Pi.add_apply, sub_self, norm_zero, add_zero] using lim
  intro x hx y hy
  refine ⟨?_, support x hx y hy⟩
  simpa only [← map_neg, neg_sub] using neg_le_neg (support y hy x hx)

/-- Extend the two endpoint inequalities from smooth data to the
admissible set with continuity in the given topology on E. -/
theorem extend (sub : D ⊆ U) (dense : U ⊆ closure D)
    (cp : ContinuousOn p U) (cl : ∀ f : F, ContinuousOn (fun x => L x f) U)
    (bound : ∀ x ∈ D, ∀ f, ‖L x f‖ ≤ ‖f‖)
    (sandwich : ∀ x ∈ D, ∀ y ∈ D, L y (p y - p x) ≤ e y - e x ∧
      e y - e x ≤ L x (p y - p x)) :
    ∃ E₀ : E → ℝ, EqOn E₀ e D ∧ ContinuousOn E₀ U ∧
      (∀ x ∈ U, ∀ f, ‖L x f‖ ≤ ‖f‖) ∧
      (∀ x ∈ U, ∀ y ∈ U, L y (p y - p x) ≤ E₀ y - E₀ x ∧
        E₀ y - E₀ x ≤ L x (p y - p x)) :=
  extend_of_upper sub dense cp cl bound (fun x hx y hy => (sandwich x hx y hy).2)

end Kahler.Aubin
