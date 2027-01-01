module

public import Kahler.TruncationScale
public import Kahler.ExponentialTransfer
public import Kahler.Pluripotential.ContactRestriction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The Moser–Trudinger inequality for energy exponent one

Di Nezza, Guedj and Lu, *Finite entropy vs finite energy*, Corollary 2.2.
Their ddᶜ is i∂∂̄/π and their full top power has mass one. We use only
p = 1 and continuous potentials. Both conventions are converted before
using the estimate in chart volume units.
-/
@[expose] public section
namespace Kahler

open MeasureTheory Set Real

/-- Shifting after rescaling fixes the maximum at −1. Division by π
converts the new scalar back to the i∂∂̄ convention. -/
theorem pi_rescale (r t : ℝ) :
    (π*r*(t+1)-1)/π = r*t - (1/π-r) := by
  field_simp [Real.pi_ne_zero]
  ring

section
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {u : X → ℝ}

theorem energy_ge_one (hu : Integrable u μ) (top : IsGreatest (range u) (-1)) :
    1 ≤ ∫ x, -u x ∂μ := by
  have le : (fun _ : X => (1 : ℝ)) ≤ fun x => -u x :=
    fun x => le_neg.mpr (top.2 (mem_range_self x))
  simpa using integral_mono (integrable_const _) hu.neg le

theorem energy_rescale (hu : Integrable u μ) (d : ℝ) :
    (∫ x, -(d * (u x + 1) - 1) ∂μ) = d * (∫ x, -u x ∂μ) + 1 - d := by
  have h1 : Integrable (fun x => u x + 1) μ := hu.add (integrable_const _)
  rw [integral_neg, integral_sub (h1.const_mul d) (integrable_const _),
    integral_const_mul, integral_add hu (integrable_const _), integral_neg]
  simp only [integral_const, probReal_univ, one_smul]
  ring

end

namespace ComplexCover.Potential

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace M]
  [MeasurableSpace M] [BorelSpace M] {a : ComplexCover ι κ M} {b : a.Potential}

/-- The cited inequality at p = 1. Full mass and finite energy are
explicit hypotheses for the moving potential, in the same units as
the reference top power. A and B precede k, v and its measure. -/
def DiNezzaGuedjLu [Fintype κ] (b : a.Potential) : Prop :=
  CompactSpace M → ConnectedSpace M → 0 < Fintype.card ι → b.Smooth → (a.wedgeMeasure b.metric univ) univ = 1 →
  ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ k : ℕ, 0 < k → ∀ (v : M → ℝ) (μ : Measure M),
    b.IsPiProduct v μ → μ univ = 1 → Integrable v μ →
    IsGreatest (range v) (-1) →
    Real.log (∫ x, Real.exp (-(k:ℝ) * v x) ∂a.wedgeMeasure b.metric univ) ≤
      A * (k:ℝ)^(1+Fintype.card ι) * (∫ x, -v x ∂μ) + B

variable [Fintype κ] [CompactSpace M] [ConnectedSpace M]
  {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure]

theorem DiNezzaGuedjLu.unitEnergy (ref : b.unitWedge.DiNezzaGuedjLu)
    (hn : 0 < Fintype.card ι) (hb : b.Smooth) (solve : b.AffineMA)
    (unit : (b.volume ν).real univ = 1) : b.UnitEnergy ν := by
  let := b.volume_finite ν
  have mass := (ENNReal.toReal_eq_one_iff _).mp unit
  have same := unitWedge_volume hn unit
  obtain ⟨A,B,hA,hB,est⟩ := ref inferInstance inferInstance hn (unitWedge_smooth hb) ((congrArg (· univ) same).trans mass)
  let d := π*b.unitScale
  have hd : 0 < d := mul_pos Real.pi_pos b.unitScale_pos
  refine ExponentialEnergy.of_rescaled_integral (b.volume ν) hd ?_ ⟨A,B,hA,hB,?_⟩
  · intro u hu cu top
    let := solve.ma_probability unit hu
    exact energy_ge_one (cu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) top
  intro k hk u hu cu top
  let μ := a.mongeAmpere ν b.metric u
  let _ : IsProbabilityMeasure μ := solve.ma_probability unit hu
  have hi : Integrable u μ := cu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have prod : b.unitWedge.IsNonPluripolar (fun x => (d*(u x+1)-1)/π) μ := by
    simp only [d,pi_rescale]
    exact solve.normalized_product hb hn unit hu _
  have original : b.unitWedge.IsPiProduct (fun x => d*(u x+1)-1) μ :=
    (solve.piProduct_normalized_iff hb).mpr prod
  have bd := est k hk _ μ original (measure_univ) (((hi.add (integrable_const _)).const_mul d).sub
    (integrable_const _)) (rescaled_isGreatest hd top)
  rw [same,energy_rescale hi] at bd
  exact bd

end ComplexCover.Potential
end Kahler
