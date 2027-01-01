module

public import Kahler.Sobolev.MovingPoincare

/-! # Null sets and integrable sources for an exponential change of measure

Null sets coincide even in the absence of a uniform lower density bound.
-/
@[expose] public section
namespace Kahler.MovingSlice
open MeasureTheory

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
  {ν : Measure X} (a : MovingSlice ν)

theorem ae_volume_iff {P : X → Prop} : (∀ᵐ x ∂a.volume, P x) ↔ ∀ᵐ x ∂ν, P x := by
  rw [volume, ae_withDensity_iff' a.integrable_exp.aemeasurable.ennreal_ofReal]
  exact ⟨fun h => h.mono fun _ hx => hx (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne',
    fun h => h.mono fun _ hx _ => hx⟩

theorem integrable_volume_iff {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {f : X → B} : Integrable f a.volume ↔ Integrable (fun x => Real.exp (a.F x) • f x) ν := by
  rw [volume, integrable_withDensity_iff_integrable_smul₀'
    a.integrable_exp.aemeasurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le]

end Kahler.MovingSlice
