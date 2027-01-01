module

public import LCMA.ProjectionCutoff
public import Kahler.ProjectedCapacity
public import Kahler.VolumeUnits
import Kahler.CoverPartition
import Kahler.CoverMass
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Projected capacity in the fixed background probability

Tian–Zheng, the second inequality in (5.28). The normalization is done
only after the estimate in moving determinant volume. No factor depending
on the regularized test or projection domain enters the constant.
-/
@[expose] public section
noncomputable section
namespace LCMA
open Kahler ComplexCover InverseCapacity Set MeasureTheory

variable {m : ℕ} {κ X : Type*} [MetricSpace X]
  {a : ComplexCover (Fin (m+1)) κ X}
local notation "Y" => (Fin m → ℂ)

/-- The energy in the complex derivative convention, with no factor
of four hidden in the choice of threshold. -/
def projectedEnergy (a : ComplexCover (Fin (m+1)) κ X) (i : κ) (χ : X → ℝ) : Y → ℝ :=
  complexFiberEnergy (a.planeTest i χ) (m+1)

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [Fintype κ]
  (b : a.Potential)
local notation "ν₀" => (MeasureTheory.volume : Measure (Fin (m+1) → ℂ))
local notation "μ₀" => b.probability ν₀

/-- Fixed before the center, metric, scale and choice of test. -/
def projectedConstant (L C τ : ℝ) : ℝ :=
  2 * fiberConstant m * L^(m+1) * b.referenceMass ν₀ * C / τ

variable {L C τ : ℝ}
theorem projectedConstant_pos [Nonempty X] (hm : 0 < m) (hl : 0 < L) (hc : 0 < C) (ht : 0 < τ) :
    0 < projectedConstant b L C τ := by
  have := b.referenceMass_pos ν₀
  have := fiberConstant_pos hm
  unfold projectedConstant
  positivity

/-- The level is taken in the open projection domain, not in an
ambient extension of the Monge–Ampère measure. -/
def ProjectionCapacity (i : κ) (d : X → ℝ) (r R L C τ : ℝ) (χ : X → ℝ) : Prop :=
  ∀ Ω : Set Y, IsOpen Ω → a.planeProjection i '' {x | d x < R} ⊆ Ω →
    ∀ MA : (Ω → ℝ) → Measure Ω, (∀ v, CapacityTest (psh Ω) v → IsLocalMA v (MA v)) →
      relativeCapacity (psh Ω) MA (Subtype.val ⁻¹' {y | τ/2 ≤ projectedEnergy a i χ y}) ≤
        ENNReal.ofReal (projectedConstant b L C τ * (μ₀).real {x | d x < 1} / r^(m+1))

variable {b} {g : a.Potential} {i : κ} {d χ : X → ℝ} {r R M A : ℝ}

theorem ProjectionCutoff.capacity [Nonempty X] (cut : ProjectionCutoff g (μ₀) d r M A L χ)
    (hm : 0 < m) (hr : 0 < r) (hl : 0 < L) (ht : 0 < τ)
    (hd : Continuous d) (gap : A < R) (src : {y | d y < R} ⊆ (a.e i).target)
    (same : ∃ φ, b.Represents g φ)
    (vol : (g.probability ν₀).real {y | d y < R} / r^(m+1) ≤
      C * (μ₀).real {y | d y < 1} / r^(m+1)) : ProjectionCapacity b i d r R L C τ χ := by
  rintro Ω op inc MA ma
  have supp : tsupport χ ⊆ {y | d y < R} := cut.support.trans fun _ hy => lt_trans hy gap
  have inside := (image_mono supp).trans inc
  have bound := g.projected_capacity hm cut.smooth (fun x => (cut.range x).1)
    (isOpen_lt hd continuous_const) supp src (div_pos hl hr).le cut.power ht op inside ma
  refine bound.trans (ENNReal.ofReal_le_ofReal ?_)
  obtain ⟨φ,rep⟩ := same
  have mass : g.referenceMass ν₀ = b.referenceMass ν₀ := (rep.mass_real a.cutoffs ν₀).symm
  rw [← g.inVolumeUnits_probability ν₀,g.inVolumeUnits_real,mass,div_pow]
  have pos := projectedConstant_pos b hm hl one_pos ht
  refine le_trans (le_of_eq ?_) (le_trans
    (mul_le_mul_of_nonneg_left vol pos.le) (le_of_eq ?_)) <;>
    unfold projectedConstant <;> ring

end LCMA
