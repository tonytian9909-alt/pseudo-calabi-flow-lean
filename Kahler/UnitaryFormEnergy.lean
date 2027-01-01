module

public import Kahler.Dbar.DbarFrame
public import Kahler.Dbar.DbarEnergy
public import Kahler.FundamentalVolume
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ring

/-! # Energies in an arbitrary pointwise unitary frame

Compute both weighted squared norms by evaluating the top form on
the columns of e. No global regularity of e or extension off U is
needed. The results agree almost everywhere for the Kähler volume.
-/

@[expose] public section
noncomputable section
namespace Kahler
open MeasureTheory Matrix MatrixCalculus ComplexHessian ComplexCoordinates
open PotentialChart (complexify)
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {U : Set (ι → ℂ)} {P : (ι → ℂ) → ℝ}
  {A e : (ι → ℂ) → Matrix ι ι ℂ}
local notation "W" => (ι → ℂ)

def UnitaryOn (U : Set W) (A e : W → Matrix ι ι ℂ) : Prop :=
  ∀ z ∈ U, (e z)ᵀ * A z * (e z).map star = 1

theorem exists_unitaryOn (pos : ∀ z ∈ U, (A z).PosDef) : ∃ e, UnitaryOn U A e := by
  choose! e he using fun z hz => exists_dbar_frame (pos z hz)
  exact ⟨e,he⟩

/-- Energy density of u dz₁ ∧ ... ∧ dzₙ in the trivialization of weight φ. -/
def topEnergyIn (e : W → Matrix ι ι ℂ) (φ : W → ℝ) (u : W → ℂ) (z : W) : ℝ :=
  ‖(e z).det * u z‖ ^ 2 * Real.exp (-2 * φ z)

/-- The antiholomorphic slot comes first, so the equation for the
coefficients is ∂̄ⱼu = Gⱼ independently of n. -/
def mixedEnergyIn (e : W → Matrix ι ι ℂ) (φ : W → ℝ) (G : W → ι → ℂ) (z : W) : ℝ :=
  (∑ j, ‖(e z).det * (∑ i, star (e z i j) * G z i)‖ ^ 2) * Real.exp (-2 * φ z)

variable {ν : Measure (ι → ℂ)}

omit [DecidableEq ι] in
theorem ae_mem_fundamentalVolume (op : IsOpen U) :
    ∀ᵐ z ∂fundamentalVolume ν U A, z ∈ U :=
  (ae_restrict_mem (μ := ν) op.measurableSet).filter_mono
    (withDensity_absolutelyContinuous _ _).ae_le

theorem UnitaryOn.topEnergy_eq (frame : UnitaryOn U A e) (op : IsOpen U)
    (Ψ : W → ℝ) (u : W → ℂ) :
    topEnergyIn e (fun z => Ψ z / 2) u =ᵐ[fundamentalVolume ν U A]
      topFormEnergy A Ψ (fun z => ‖u z‖ ^ 2) := by
  filter_upwards [ae_mem_fundamentalVolume op] with z hz
  rw [topEnergyIn, dbar_frame_det_apply (frame z hz), topFormEnergy,
    show -2 * (Ψ z / 2) = -Ψ z by ring, mul_assoc]

theorem UnitaryOn.mixedEnergy_eq (frame : UnitaryOn U (gram X Y (complexify P)) e)
    (op : IsOpen U) (Ψ : W → ℝ) (G : W → ι → ℂ) :
    mixedEnergyIn e (fun z => Ψ z / 2) G =ᵐ[fundamentalVolume ν U (gram X Y (complexify P))]
      topFormEnergy (gram X Y (complexify P)) Ψ (formEnergy P G) := by
  filter_upwards [ae_mem_fundamentalVolume op] with z hz
  rw [mixedEnergyIn, dbar_frame_norm_apply (frame z hz), topFormEnergy, formEnergy,
    show -2 * (Ψ z / 2) = -Ψ z by ring, mul_assoc]

end Kahler
