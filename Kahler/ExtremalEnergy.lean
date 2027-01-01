module

public import Kahler.Pluripotential.InverseCapacity
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Positivity

/-! # Energy of a scaled relative extremal function

The measure operator is supplied separately from its scaling property.
The energy computation only uses concentration at level −1. In
particular, pointwise regularity on the entire compact set is unnecessary.
-/
@[expose] public section
noncomputable section
namespace Kahler.InverseCapacity
open MeasureTheory Set

variable {X : Type*} [MeasurableSpace X] {N : ℕ} {c : ℝ}
  {MA : (X → ℝ) → Measure X} {h : X → ℝ}

/-- Local energy with the positive sign on nonpositive functions. -/
def energy (MA : (X → ℝ) → Measure X) (u : X → ℝ) : ℝ :=
  ∫ x, -u x ∂MA u

/-- Properties of one relative extremal function used in the increment
argument. The operator and the reference capacity are on a fixed domain. -/
structure Extremal (MA : (X → ℝ) → Measure X) (N : ℕ) (h : X → ℝ) (c : ℝ) : Prop where
  pos : 0 < c
  lower : ∀ x, -1 ≤ h x
  mass : (MA h).real univ = c
  level : ∀ᵐ x ∂MA h, h x = -1
  scale : ∀ s : ℝ, 0 < s → MA (s • h) = ENNReal.ofReal (s ^ N) • MA h

theorem level_of_support {μ : Measure X} {E Z : Set X}
    (support : μ Eᶜ = 0) (exceptional : μ Z = 0) (eq : ∀ x ∈ E \ Z, h x = -1) :
    ∀ᵐ x ∂μ, h x = -1 := by
  have he : ∀ᵐ x ∂μ, x ∈ E := support
  have hz := measure_eq_zero_iff_ae_notMem.mp exceptional
  filter_upwards [he, hz] with x hx hx' using eq x ⟨hx,hx'⟩

theorem Extremal.scaled_energy (e : Extremal MA N h c) {s : ℝ} (hs : 0 < s) :
    energy MA (s • h) = s ^ (N+1) * c := by
  have eq : (fun x => -(s • h) x) =ᵐ[MA h] fun _ => s := by
    filter_upwards [e.level] with x hx
    simp [hx]
  rw [energy, e.scale s hs, integral_smul_measure, ENNReal.toReal_ofReal (pow_nonneg hs.le _),
    integral_congr_ae eq, integral_const, e.mass, smul_eq_mul, smul_eq_mul,
    pow_succ, mul_assoc, mul_comm s]

theorem Extremal.normalized_energy (e : Extremal MA N h c) (hN : 0 < N) :
    energy MA (radius N c • h) = radius N c := by
  rw [e.scaled_energy (radius_pos _ e.pos), pow_succ', mul_assoc, normalized hN e.pos, mul_one]

end Kahler.InverseCapacity
