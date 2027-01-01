module

public import Kahler.ClosedForm
public import Kahler.HolomorphicAtlas
public import Kahler.Pluripotential.ContinuousWedgeProduct
public import Kahler.WeightedProbability
public import Kahler.WedgeProbability
import Kahler.LpTruncation
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! # Kołodziej's continuous solution for densities in a fixed Lʳ ball

Acta Math. 180 (1998), §2.3 and Theorem 2.4.2, with the Lʳ case
of §2.5 (Example 2, p. 91). Use the original top power and the
paper's ddᶜ = 2i∂∂̄ in the reference. The normalized conclusion
has probability Lʳ radius 2 and uses i∂∂̄.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MeasureTheory Set
open scoped ENNReal Manifold ContDiff

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [MetricSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
  {a : ComplexCover ι κ X} {b : a.Potential}

/-- External existence and oscillation bound. The interval can move
by an arbitrary additive constant, but its length cannot depend on F. -/
def Kolodziej (b : a.Potential) : Prop :=
  letI := a.realAtlas
  CompactSpace X → ConnectedSpace X → IsManifold 𝓘(ℂ, ι → ℂ) ∞ X →
    0 < Fintype.card ι → (Form.metric b).IsKahler →
    let μ := a.wedgeMeasure b.metric univ
    ∀ r : ℝ, 1 < r → ∃ C : ℝ, 0 ≤ C ∧ ∀ F : X → ℝ,
      (∀ x, 0 ≤ F x) → (∫ x, F x ∂μ) = b.topMass → MemLp F (ENNReal.ofReal r) μ →
      (∫ x, |F x| ^ r ∂μ) ≤ b.topMass * (2:ℝ)^r →
        ∃ ψ : C(X, ℝ), b.IsBedfordTaylor (fun x => 2 * ψ x) (weightMeasure μ F) ∧
          ∃ l : ℝ, ∀ x, l ≤ ψ x ∧ ψ x ≤ l + C

variable (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

/-- Conversion to the arbitrary chart Haar convention is independent
of the chosen density or of its lower and upper bounds. -/
theorem Kolodziej.normalized [ConnectedSpace X] (ref : b.Kolodziej)
    (hn : 0 < Fintype.card ι) (hb : b.Smooth) {r : ℝ} (hr : 1 < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ F : X → ℝ,
      (∀ x, 0 ≤ F x) → (∫ x, F x ∂b.probability ν) = 1 →
      MemLp F (ENNReal.ofReal r) (b.probability ν) →
      lpNorm F (ENNReal.ofReal r) (b.probability ν) ≤ 2 →
        ∃ ψ : C(X, ℝ), b.IsBedfordTaylor ψ
          ((a.wedgeMeasure b.metric univ univ) • weightMeasure (b.probability ν) F) ∧
          ∃ l : ℝ, ∀ x, l ≤ ψ x ∧ ψ x ≤ l + C := by
  obtain ⟨C,hC,solve⟩ := ref inferInstance inferInstance a.complexAtlas_smooth hn
    (Form.locallyKahler_metric hb).isKahler r hr
  refine ⟨2*C,mul_nonneg zero_le_two hC,fun F pos mass mem cap => ?_⟩
  have hp := zero_lt_one.trans hr
  rw [b.wedge_probability ν] at solve
  have vol := b.topMass_pos.le
  have id : (∫ x, F x ∂(ENNReal.ofReal b.topMass • b.probability ν)) = b.topMass := by
    rw [integral_smul_measure,ENNReal.toReal_ofReal vol,smul_eq_mul,mass,mul_one]
  obtain ⟨ψ,power,l,osc⟩ := solve F pos id (mem.smul_measure ENNReal.ofReal_ne_top) (by
    rw [integral_smul_measure,ENNReal.toReal_ofReal vol,smul_eq_mul,
      ← lpNorm_rpow_eq_integral_abs hp mem]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow lpNorm_nonneg cap hp.le) vol)
  rw [weightMeasure, withDensity_smul_measure] at power
  rw [b.wedge_mass]
  refine ⟨(2:ℝ) • ψ,power,2*l,fun x => ?_⟩
  rw [← mul_add]
  exact ⟨mul_le_mul_of_nonneg_left (osc x).1 zero_le_two,
    mul_le_mul_of_nonneg_left (osc x).2 zero_le_two⟩

end Kahler.ComplexCover.Potential
