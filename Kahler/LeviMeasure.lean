module

public import Kahler.Pluripotential.WeakLevi
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Kahler.TestRestriction
import Kahler.LeviFunctional
import Kahler.PositiveExtension
import Mathlib.Tactic.NormNum

/-! # Positive directional Levi measures

For each fixed direction the tested second derivative is a positive
functional on smooth tests. Extend it on the open set itself so that
its representing measure carries no arbitrary boundary values.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Set TopologicalSpace
open scoped Distributions ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [MeasurableSpace E] {ν : Measure E} {U : Set E} {u : E → ℝ}

/-- Demailly I, Theorem 5.8. The positive
measure paired against g represents ∂ᵥ ∂̄ᵥ u, one quarter of the real
Laplacian along the line. -/
def DirectionalLeviMeasures (ν : Measure E) (U : Set E) (u : E → ℝ) : Prop :=
  ∀ v : E, ∃ μ : Measure U, μ.Regular ∧ IsLocallyFiniteMeasure μ ∧
    ∀ g : E → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ U →
      (∫ x : U, g x ∂μ) = (∫ x, u x * lineTrace v g x ∂ν) / 4

/-- Locally integrable weights, including singular logarithmic poles. -/
structure PositiveLeviCurrent (ν : Measure E) (U : Set E) (u : E → ℝ) : Prop where
  integrable : LocallyIntegrableOn u U ν
  direction : DirectionalLeviMeasures ν U u

/-- The continuous case used by the compact Kähler envelope estimates. -/
structure HasLeviMeasures (ν : Measure E) (U : Set E) (u : E → ℝ) : Prop where
  cont : ContinuousOn u U
  direction : DirectionalLeviMeasures ν U u

theorem DirectionalLeviMeasures.nonneg (h : DirectionalLeviMeasures ν U u) (v : E) (g : E → ℝ)
    (hg : ContDiff ℝ ∞ g) (compact : HasCompactSupport g) (sub : tsupport g ⊆ U) (pos : ∀ x, 0 ≤ g x) :
    0 ≤ ∫ x, u x * lineTrace v g x ∂ν := by
  obtain ⟨μ,_,_,eq⟩ := h v
  have nonneg : 0 ≤ (∫ x : U, g x ∂μ) := integral_nonneg fun x => pos x
  rw [eq g hg compact sub] at nonneg
  simpa only [zero_mul] using (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mp nonneg

theorem HasLeviMeasures.weak (h : HasLeviMeasures ν U u) : ContinuousWeakPSHOn ν U u :=
  ⟨h.cont,h.direction.nonneg⟩

variable [BorelSpace E] [FiniteDimensional ℝ E] [ν.IsAddHaarMeasure]

theorem HasLeviMeasures.current (h : HasLeviMeasures ν U u) (op : IsOpen U) :
    PositiveLeviCurrent ν U u :=
  ⟨h.cont.locallyIntegrableOn op.measurableSet,h.direction⟩

omit [ν.IsAddHaarMeasure] in
theorem PositiveLeviCurrent.of_nonneg (op : IsOpen U) (loc : LocallyIntegrableOn u U ν)
    (nn : ∀ (v : E) (g : E → ℝ), ContDiff ℝ ∞ g → HasCompactSupport g →
      tsupport g ⊆ U → (∀ x, 0 ≤ g x) → 0 ≤ ∫ x, u x * lineTrace v g x ∂ν) :
    PositiveLeviCurrent ν U u := by
  refine ⟨loc,?_⟩
  intro v
  let Ω : Opens E := ⟨U,op⟩
  let : LocallyCompactSpace U := op.locallyCompactSpace
  let L := (4 : ℝ)⁻¹ • leviFunctional ν Ω loc v
  have pos (g : 𝓓(Ω, ℝ)) (hg : 0 ≤ testRestriction Ω g) : 0 ≤ L g := by
    apply mul_nonneg (by norm_num : 0 ≤ (4 : ℝ)⁻¹)
    rw [leviFunctional_apply]
    refine nn v g g.contDiff g.hasCompactSupport g.tsupport_subset ?_
    intro x
    by_cases hx : x ∈ U
    · exact hg ⟨x,hx⟩
    · exact le_of_eq (g.zero_on_compl hx).symm
  obtain ⟨μ,reg,fin,eq⟩ := exists_measure_of_positive_extension (testRestriction Ω)
    (testRestriction_injective Ω) (testRestriction_cofinal Ω) L pos
  refine ⟨μ,reg,fin,?_⟩
  intro g hg compact sub
  let p : 𝓓(Ω, ℝ) := ⟨g,hg,compact,sub⟩
  have e := eq p
  change (∫ x : U, g x ∂μ) = (4 : ℝ)⁻¹ * leviFunctional ν Ω loc v p at e
  rw [e,leviFunctional_apply,div_eq_inv_mul]
  rfl

theorem ContinuousWeakPSHOn.measures (h : ContinuousWeakPSHOn ν U u) (op : IsOpen U) :
    HasLeviMeasures ν U u :=
  ⟨h.cont,(PositiveLeviCurrent.of_nonneg op
    (h.cont.locallyIntegrableOn op.measurableSet) h.nonneg).direction⟩

end Kahler
