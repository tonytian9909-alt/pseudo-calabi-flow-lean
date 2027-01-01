module

public import Kahler.ExtremalPeak
public import Kahler.WeightedProbability
public import Kahler.PowerMinimum
public import Kahler.QuotientVariance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Holomorphic perturbations of the extremal problem

The null set in the base measure matters. Vanishing mass for the
weighted measure alone would not justify discarding the competitor's
values there. The class of competitors enters only through two linear
variations vanishing at the pole.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Filter

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {φ : X → ℝ} {q : X} {S : Set (X → ℂ)} {j : ℕ} {b : ℝ} {h g : X → ℂ}

/-- Transfer an integrable function in the weighted space even if its
measurability outside the chart is unknown. -/
theorem weightMeasure_factor {w F f : X → ℝ} (hw : ∀ x, 0 ≤ w x)
    (hi : Integrable w μ) (int : Integrable f (weightMeasure μ w))
    (eq : ∀ᵐ x ∂μ, F x = f x * w x) :
    Integrable F μ ∧ (∫ x, F x ∂μ) = ∫ x, f x ∂weightMeasure μ w := by
  let u := int.aemeasurable.mk f
  have rep : f =ᵐ[weightMeasure μ w] u := int.aemeasurable.ae_eq_mk
  have matchμ := (ae_withDensity_iff' hi.aemeasurable.ennreal_ofReal).mp rep
  have prod : F =ᵐ[μ] fun x => u x * w x := by
    filter_upwards [matchμ,eq] with x hx he
    rw [he]
    rcases (hw x).eq_or_lt with hz|hp
    · rw [← hz,mul_zero,mul_zero]
    · rw [hx (ENNReal.ofReal_pos.mpr hp).ne']
  obtain ⟨it,key⟩ := weightMeasure_transfer hw hi int.aemeasurable.measurable_mk (int.congr rep)
  exact ⟨it.congr prod.symm,(integral_congr_ae prod).trans
    (key.trans (integral_congr_ae rep.symm))⟩

namespace WeightedMinimum

/-- If the perturbation is h times a normalized multiplier, its b-moment
is at least one. -/
theorem multiplier (r : WeightedMinimum μ φ q S j b h) {v : X → ℂ}
    (mem : g ∈ S) (val : g q = 1) (eq : ∀ᵐ x ∂μ, g x = h x * v x)
    (int : Integrable (fun x => ‖v x‖^b)
      (weightMeasure μ (extremalDensity μ φ q j b h))) :
    1 ≤ ∫ x, ‖v x‖^b ∂weightMeasure μ (extremalDensity μ φ q j b h) := by
  obtain ⟨nn,hi,_,_⟩ := r.normalized
  let I := extremalMass μ φ q j b h
  have hp : 0 < I := r.pos
  have rel : ∀ᵐ x ∂μ, scaledWeight φ q j b g x / I =
      ‖v x‖^b * extremalDensity μ φ q j b h x := by
    filter_upwards [eq] with x hx
    rw [extremalDensity,scaledWeight_apply,scaledWeight_apply,hx,norm_mul,
      Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
    unfold I
    ring
  obtain ⟨good,ev⟩ := weightMeasure_factor nn hi int rel
  have test : Integrable (scaledWeight φ q j b g) μ := by
    simpa only [div_mul_cancel₀ _ hp.ne'] using good.mul_const I
  rw [← ev,integral_div,le_div_iff₀ hp,one_mul]
  exact r.least _ mem val test

theorem perturbation (r : WeightedMinimum μ φ q S j b h)
    (hb : 0 < b) (hi : b ≤ 1/2) (nz : ∀ᵐ x ∂μ, h x ≠ 0)
    (stable : ∀ c : ℂ, (fun x => h x + c * (g x - g q * h x)) ∈ S)
    (int : MemLp (fun x => g x / h x) 2 (weightMeasure μ (extremalDensity μ φ q j b h))) :
    let ν := weightMeasure μ (extremalDensity μ φ q j b h)
    let v x := g x / h x - g q
    (∫ x, (v x).re ∂ν) = 0 ∧ (∫ x, (v x).im ∂ν) = 0 ∧
    (1-b) * (∫ x, (v x).re^2 ∂ν) ≤ ∫ x, (v x).im^2 ∂ν := by
  intro ν v
  obtain ⟨nn,iw,one,_⟩ := r.normalized
  let _ : IsProbabilityMeasure ν := weightMeasure_probability nn iw one
  have m : MemLp v 2 ν := int.sub (memLp_const (g q))
  have min (u : ℂ) (t : ℝ) :
      1 ≤ ∫ x, ‖1 + (t : ℂ) * (u * v x)‖^b ∂ν := by
    refine r.multiplier (v := fun x => 1 + (t : ℂ) * (u * v x))
      (stable ((t : ℂ)*u)) (by simp [r.value]) ?_
      (integrable_perturbation (m.const_mul u) hb hi t)
    filter_upwards [nz] with x hx
    dsimp only [v]
    field_simp
  have real := power_minimum m hb hi (fun t => by simpa only [one_mul] using min 1 t)
  have imag := (power_minimum (m.const_mul Complex.I) hb hi (min Complex.I)).1
  simp only [Complex.mul_re,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub,
    integral_neg,neg_eq_zero] at imag
  exact ⟨real.1,imag,real.2⟩

end WeightedMinimum
end Kahler
