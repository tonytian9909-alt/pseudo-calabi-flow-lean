module

public import Kahler.RechartDescent
public import Kahler.RechartEnergy
public import Kahler.RepresentedOperators

/-! # The energy slice and normalized Poisson equation under refinement

The chart potentials used for a given global perturbation may be chosen
independently on the two covers. Neither the prescribed energy nor the
constant in the Poisson equation depends on that choice.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Rechart
open MeasureTheory

variable {ι κ M J : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype J]

section
variable [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  {a : ComplexCover ι κ M} (r : a.Rechart J) {b u : a.Potential}
  {v : r.atlas.Potential} {φ : M → ℝ} (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

/-- Both scalar regularity and the value of the energy descend. -/
theorem energy_iff (b : a.Potential) (φ : M → ℝ) (c : ℝ) :
    (r.atlas.SmoothScalar φ ∧ ∃ v, (r.pull b).Represents v φ ∧
        (r.pull b).aubinMabuchi ν v φ = c) ↔
    (a.SmoothScalar φ ∧ ∃ u, b.Represents u φ ∧ b.aubinMabuchi ν u φ = c) := by
  rw [r.smooth_iff]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨v,q,e⟩
    obtain ⟨u,p⟩ := (r.admissible_iff b).mp ⟨v,q⟩
    rw [(q.zero_of_same (r.represents p)).aubinMabuchi_eq_of_zero, r.aubinMabuchi] at e
    exact ⟨u,p,e⟩
  · rintro ⟨u,p,e⟩
    exact ⟨_,r.represents p,(r.aubinMabuchi b u ν φ).trans e⟩

theorem poisson_iff (p : b.Represents u φ) (q : (r.pull b).Represents v φ)
    (P : M → ℝ) (R : ℝ) :
    (r.atlas.Twice P ∧ (∀ x, v.laplacian P x = R - ((r.pull b).frame v x).traceRicci) ∧
      (∫ x, P x ∂v.probability ν) = 0) ↔
    (a.Twice P ∧ (∀ x, u.laplacian P x = R - (b.frame u x).traceRicci) ∧
      (∫ x, P x ∂u.probability ν) = 0) := by
  rw [r.twice_iff]
  apply and_congr_right
  intro h
  have z := q.zero_of_same (r.represents p)
  simp only [z.laplacian_eq_of_zero, z.traceRicci_eq_of_zero, z.probability_eq_of_zero,
    r.laplacian u h, r.traceRicci, r.probability]

end

variable [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
  {a : ComplexCover ι κ M} (r : a.Rechart J) {b u : a.Potential}
  {v : r.atlas.Potential} {φ : M → ℝ} (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

theorem mabuchi_of_represents (p : b.Represents u φ) (q : (r.pull b).Represents v φ) :
    (r.pull b).mabuchi ν v φ = b.mabuchi ν u φ := by
  rw [Potential.Represents.mabuchi_eq_of_zero ν (q.zero_of_same (r.represents p)), r.mabuchi]

end Kahler.ComplexCover.Rechart
