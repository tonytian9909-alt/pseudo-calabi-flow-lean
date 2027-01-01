module

public import Kahler.CoverCurvature
public import Kahler.CoverShift
public import PCF.W1pEstimate.CoverFamily
public import PCF.W1pEstimate.Static.CoverBounds
public import PCF.W1pEstimate.Static.CoverPotential

/-! # Static comparison for arbitrary representatives of a Kähler class

Normalize the potential at one point to use its oscillation bound.
The two gradient lengths are intrinsic, so this normalization leaves
the comparison for every state unchanged. The pressure and solution
predicate are arbitrary throughout.
-/
@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.CoverFamily
open Kahler MeasureTheory Static

variable {M H κ : Type*} [MetricSpace M] {n : ℕ} {a : ComplexCover (Fin n) κ M}
  (c : CoverFamily a H)

def center (o : M) : CoverFamily a H where
  b := c.b
  u h := (c.u h).shift (c.φ h o)
  φ h x := c.φ h x - c.φ h o
  represents h := (c.represents h).shift (c.φ h o)

theorem center_F (o : M) (h : H) : (c.center o).F h = c.F h :=
  c.b.shift_ratio (c.u h) (c.φ h o)

theorem center_equation (o : M) (P : H → M → ℝ) (sol : (ℝ → H) → Set ℝ → Prop) :
    (c.center o).equation P sol = c.equation P sol := by
  unfold equation
  rw [funext (c.center_F o)]

variable [MeasurableSpace M] [BorelSpace M] [Fintype κ]

section Norms
variable (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]

theorem center_moving (o : M) (h : H) : (c.center o).moving ν h = c.moving ν h :=
  (c.u h).shift_volume (c.φ h o) ν

theorem grad_eq_length (p : ℝ) (h : H) :
    c.grad ν p h = moment (c.moving ν h) p ((c.u h).length (c.F h)) ^ p⁻¹ := by
  rw [F, length_density]
  rfl

theorem background_eq_length (q : ℝ) (h : H) :
    c.background ν q h = sobolev (c.b.volume ν) q (c.F h) (c.b.length (c.F h)) := by
  rw [F, length_density_fixed]
  rfl

theorem center_grad (o : M) (p : ℝ) (h : H) : (c.center o).grad ν p h = c.grad ν p h := by
  rw [grad_eq_length, grad_eq_length, center_F, center_moving]
  exact congrArg (fun d => moment (c.moving ν h) p (d (c.F h)) ^ p⁻¹)
    ((c.u h).shift_length (c.φ h o))

theorem center_background (o : M) (q : ℝ) (h : H) :
    (c.center o).background ν q h = c.background ν q h := by
  rw [background_eq_length, background_eq_length, center_F]
  rfl

theorem center_norms (o : M) {q α : ℝ} (hq : 2 * (n : ℝ) < q)
    (ha : 0 < α) (hl : α < 1) (potential : ℝ → H → ℝ) :
    (c.center o).norms ν hq ha hl potential = c.norms ν hq ha hl potential := by
  unfold norms
  rw [funext fun p => funext (c.center_grad ν o p),
    funext fun r => funext (c.center_background ν o r)]

end Norms

variable [CompactSpace M] [Nonempty M] (w : a.Partition)
  (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]
  (hp : UniformMovingPoincare (c.b.energyFamily w ν))
  (hs : UniformMovingSobolev n (c.b.energyFamily w ν))

include hp hs

theorem center_bound (o : M) : (c.center o).PotentialBound := by
  intro B hB
  obtain ⟨A, _, hA⟩ := uniform_cover_potential w ν hp hs hB
  refine ⟨A, fun h hf x => ?_⟩
  rw [center_F] at hf
  exact hA (c.u h) hf (c.φ h) (c.represents h) x o

/-- Neither curvature nor the choice of representative is an input.
The two uniform functional inequalities are imposed on the background
class before any density or gradient bound is given. -/
theorem comparison_of_energy {q α : ℝ} (hq : 2 * (n : ℝ) < q) (ha : 0 < α)
    (hl : α < 1) (potential : ℝ → H → ℝ) (P : H → M → ℝ)
    (sol : (ℝ → H) → Set ℝ → Prop) :
    Comparison (c.equation P sol) (c.norms ν hq ha hl potential) := by
  obtain ⟨o⟩ := ‹Nonempty M›
  obtain ⟨K, hk, lower⟩ := c.b.uniform_bisectional
  have h := (c.center o).comparison ν hq ha hl potential P sol w hs.1 hk
    (fun j => lower ((c.center o).u j)) (c.center_bound w ν hp hs o)
  rw [center_norms] at h
  simpa only [Comparison, equation, center_F] using h

end PCF.ContinuationEstimates.CoverFamily
