module

public import Kahler.FormPotentials
public import Kahler.FormEnergy
public import Kahler.Energy.AubinMixed
import Kahler.CoverPartition

/-! # The zero-energy slice of a Kähler form

Neither the slice nor K-energy uses a choice of local primitive or Haar
measure. Both use the full top power divided by one fixed background mass.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover
open MeasureTheory Set

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [MeasurableSpace X]

namespace Form
variable [TopologicalSpace X] {a : ComplexCover ι κ X} (G : a.Form)

/-- Test f against the top power of the perturbation by φ. -/
def meanAt (φ f : X → ℝ) :=
  (∫ x, f x ∂G.perturbedVolume φ) / (G.perturbedVolume 0).real univ

/-- Integrate the potential along the affine segment from the origin. -/
def aubinEnergy (f : X → ℝ) :=
  ∫ t in (0:ℝ)..1, G.meanAt (t • f) f

/-- Smooth positive perturbations with the additive constant fixed by E. -/
def energySlice : Set (X → ℝ) := {f | G.smoothPotential 1 f ∧ G.aubinEnergy f = 0}

/-- Mabuchi's functional based at zero, in the same units as the path length. -/
def kEnergy (f : X → ℝ) := G.segmentEnergy 1 0 f / (G.perturbedVolume 0).real univ

end Form

variable [MetricSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover ι κ X} {b u : a.Potential} {f : X → ℝ}
  (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

namespace Potential.Represents
variable (p : b.Represents u f)
include p

theorem meanAt_eq (g : X → ℝ) :
    (Form.metric b).meanAt f g = ∫ x, g x ∂u.probability ν := by
  rw [Form.meanAt, p.perturbedVolume_eq, b.represents_self.perturbedVolume_eq,
    u.integral_topPower, p.topMass_eq, u.probability_eq_riemannian ν]
  exact mul_div_cancel_left₀ _ b.topMass_pos.ne'

theorem aubinEnergy_eq :
    (Form.metric b).aubinEnergy f = b.aubinMabuchi ν u f := by
  unfold Form.aubinEnergy aubinMabuchi
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro t ht
  exact (p.segment ht).meanAt_eq ν f

theorem aubinEnergy_eq_mixed :
    (Form.metric b).aubinEnergy f = p.mixedEnergy ν :=
  (p.aubinEnergy_eq ν).trans (p.aubinMabuchi_eq_mixedEnergy ν a.cutoffs)

theorem kEnergy_eq :
    (Form.metric b).kEnergy f = b.mabuchi ν u f := by
  rw [Form.kEnergy, b.represents_self.segmentEnergy_eq ν p,
    b.represents_self.perturbedVolume_eq, sub_zero]
  exact mul_div_cancel_left₀ _ b.topMass_pos.ne'

end Potential.Represents

theorem Form.mem_energySlice_iff :
    f ∈ (metric b).energySlice ↔
      a.SmoothScalar f ∧ ∃ u, b.Represents u f ∧ b.aubinMabuchi ν u f = 0 := by
  simp only [energySlice, mem_ofPred_eq, smoothPotential_one_iff]
  constructor
  · rintro ⟨⟨s,u,p⟩,z⟩
    exact ⟨s,u,p,(p.aubinEnergy_eq ν).symm.trans z⟩
  · rintro ⟨s,u,p,z⟩
    exact ⟨⟨s,u,p⟩,(p.aubinEnergy_eq ν).trans z⟩

end Kahler.ComplexCover
