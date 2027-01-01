module

public import Kahler.AtlasAlpha
public import Kahler.DiscIntegrability
public import Kahler.UnitAlpha
public import Kahler.Pluripotential.PSHCover
import Kahler.WedgeProbability
import Mathlib.Tactic.Ring

/-! # Exponential integrability of continuous Kähler potentials

The estimates follow from the planar logarithmic kernel. No global
Monge–Ampère equation is needed to estimate distributionally positive
potentials. The unit statement uses the top exterior power and the
i∂∂̄/π convention.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MeasureTheory Set Real

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

theorem alphaInvariant [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] [ConnectedSpace X] {a : ComplexCover ι κ X} (b : a.Potential)
    (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure] :
    AlphaInvariant (fun f => ∫ x, f x ∂b.probability ν) b.WeakPSH :=
  discAlpha.invariant b ν

/-- Passing from weak tests to continuous upper tests on the same
background preserves both the exponent and the integral bound. -/
theorem upperAlphaInvariant [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] [ConnectedSpace X] {a : ComplexCover ι κ X} (b : a.Potential)
    (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure] :
    AlphaInvariant (fun f => ∫ x, f x ∂b.probability ν) (a.UpperTest b.metric) := by
  obtain ⟨ε,C,he,hC,est⟩ := b.alphaInvariant ν
  exact ⟨ε,C,he,hC,fun u test cu => est u (weakPSH_iff_upperTest.mpr ⟨cu,test⟩) cu⟩

theorem unitAlpha [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {a : ComplexCover ι κ X} (b : a.Potential) : b.UnitAlpha := by
  let := a.realAtlas
  intro _ _ _ _ _ _ _ _ unit
  obtain ⟨ε,C,he,hC,est⟩ := b.alphaInvariant MeasureTheory.volume
  rw [b.wedge_probability MeasureTheory.volume,← b.wedge_mass,unit,one_smul]
  refine ⟨ε/π,C,div_pos he pi_pos,hC,?_⟩
  intro v current top
  have norm : IsGreatest (range fun x => v x / π) 0 := by
    obtain ⟨x,hx⟩ := top.1
    refine ⟨⟨x,by simp only [hx,zero_div]⟩,?_⟩
    rintro _ ⟨y,rfl⟩
    exact div_nonpos_of_nonpos_of_nonneg (top.2 (mem_range_self y)) pi_pos.le
  have eq (x : X) : ε / π * |v x| = -ε * (v x / π) := by
    rw [abs_of_nonpos (top.2 (mem_range_self x))]
    ring
  simp only [eq]
  exact est _ current.weak current.psh.continuous norm

end Kahler.ComplexCover.Potential
