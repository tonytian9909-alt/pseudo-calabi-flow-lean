module

public import Kahler.FiberMoment
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # High cutoffs over low-energy fibers

The threshold for the cutoff precedes the choice of domain and test.
The resulting linear dependence on τ lets us fix τ uniformly later.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Set
open scoped ContDiff

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
  {ν : Measure Y} [ν.IsAddHaarMeasure]

/-- The Markov step of (5.29) in any normalization of the base volume. -/
theorem fiber_sublevel_loss (n : ℕ) (hn : 2 ≤ n) {a : ℝ} (ha : 0 < a) :
    ∃ L : ℝ, 0 < L ∧ ∀ {χ : Y × ℂ → ℝ} {D : Set (Y × ℂ)},
      ContDiff ℝ ∞ χ → HasCompactSupport χ → (∀ p, 0 ≤ χ p) →
      MeasurableSet D → IsCompact (closure D) → tsupport χ ⊆ D →
      ∀ τ : ℝ, 0 ≤ τ →
        (ν.prod volume).real ((D ∩ {x | fiberEnergy χ n x.1 ≤ τ}) ∩ {x | a ≤ χ x}) ≤
          L * τ * (ν.prod volume).real D := by
  obtain ⟨C,hc,estimate⟩ := fiber_sublevel_moment (ν := ν) n hn
  refine ⟨C / a^n,by positivity,?_⟩
  intro χ D reg compact nn meas closed sub τ ht
  let E := D ∩ {x | fiberEnergy χ n x.1 ≤ τ}
  let S := E ∩ {x | a ≤ χ x}
  have mE : MeasurableSet E := meas.inter (measurableSet_le
    ((contDiff_fiberEnergy reg compact n).continuous.comp continuous_fst).measurable
    measurable_const)
  have mS : MeasurableSet S := mE.inter (measurableSet_le measurable_const reg.continuous.measurable)
  have int : IntegrableOn (fun x => χ x ^ n) E (ν.prod volume) :=
    ((reg.continuous.pow n).continuousOn.integrableOn_compact closed).mono_set
      (inter_subset_left.trans subset_closure)
  have finite : (ν.prod (volume : Measure ℂ)) S ≠ ⊤ :=
    ne_top_of_le_ne_top closed.measure_lt_top.ne (measure_mono
      (inter_subset_left.trans (inter_subset_left.trans subset_closure)))
  have low := setIntegral_mono_on (integrableOn_const (C := a^n) finite)
    (int.mono_set (show S ⊆ E from inter_subset_left)) mS
    (fun x hx => pow_le_pow_left₀ ha.le hx.2 n)
  rw [setIntegral_const,smul_eq_mul] at low
  have up := low.trans ((setIntegral_mono_set int
    (ae_of_all _ fun x => pow_nonneg (nn x) _) (ae_of_all _ inter_subset_left)).trans
      (estimate reg compact nn meas closed sub τ ht))
  exact ((le_div_iff₀ (pow_pos ha n)).mpr up).trans_eq (by ring)

end Kahler
