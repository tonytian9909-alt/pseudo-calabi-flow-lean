module

public import Kahler.CurveEnergy
public import Kahler.RealEnergy
public import Kahler.CenteredSobolev
public import Kahler.WeightedFourth
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Transferring fixed moments to a moving curve

Hölder changes the measure, and conformal invariance identifies
the energies. The fixed estimate can come from a local Sobolev
argument or an exponential integral bound.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open MeasureTheory

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [TopologicalSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
  {a : ComplexCover ι κ X} {b : a.Potential}

/-- Transfer the background estimate at 4p/(p-1) by Hölder, change the
mean, and use the conformal invariance of energy. No lower bound on
the density is required. -/
theorem curve_moving_of_moments
    (one : Fintype.card ι = 1) (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
    {p B : ℝ} (hp : 1 < p) (hB : 0 < B)
    (moments : ∀ {q : ℝ}, 0 < q → ∃ C : ℝ, 0 ≤ C ∧ ∀ f : X → ℝ,
      (∀ i, ContDiffOn ℝ 1 (f ∘ a.e i) (a.e i).source) →
      (moment b.riemannianProbability (2*q)
        (fun x => |f x - ∫ y, f y ∂b.riemannianProbability|)) ^ q⁻¹ ≤ C * b.realEnergy f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v, (b.energyFamily w ν v).densityMoment p ≤ B →
      (b.energyFamily w ν v).CenteredSobolev 2 C := by
  let r := p / (p-1)
  have hr : 0 < r := div_pos (zero_lt_one.trans hp) (sub_pos.mpr hp)
  obtain ⟨C,hC,bound⟩ := moments (mul_pos zero_lt_two hr)
  refine ⟨8 * B ^ (2*p)⁻¹ * C, by positivity, fun v hv f hf => ?_⟩
  let u := b.energyFamily w ν v
  let m := ∫ y, f y ∂b.probability ν
  have reg : ∀ i, ContDiffOn ℝ 1 (f ∘ a.e i) (a.e i).source := hf.1
  have bg := bound f reg
  rw [← b.probability_eq_riemannian ν, show b.realEnergy f = _ from
    b.realEnergy_eq w ν b.origin reg, ← b.curve_energy_eq w ν one v] at bg
  have transfer := weighted_moment_le u.continuous (hg := hf.2.1.sub (continuous_const (y := m)))
    hp zero_lt_two hv
  refine (centered_moment_le u.volume hf.2.1 one_lt_two m).trans ?_
  unfold moment
  rw [u.integral_volume]
  refine (mul_le_mul_of_nonneg_left (transfer.trans
    (mul_le_mul_of_nonneg_left bg (Real.rpow_nonneg hB.le _))) (by norm_num : (0:ℝ) ≤ 4)).trans_eq ?_
  ring

end Kahler.ComplexCover.Potential
