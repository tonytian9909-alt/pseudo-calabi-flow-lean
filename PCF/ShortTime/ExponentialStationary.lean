module

public import PCF.Stability.CoverStability
public import PCF.Stability.Projection.StationaryState
public import PCF.ShortTime.ExponentialGauge

/-! # No gauge drift at a cscK limit

The vanishing of the energy-gauge velocity identifies its pressure
with the log volume ratio. Conservation of total volume then supplies
Chen–Zheng (3.7), even after restoring an arbitrary additive constant.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow.CoverChart
open Kahler MeasureTheory Set PCF.ParabolicTheory

variable {H X κ E F : Type*} [MetricSpace X] [CompactSpace X] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ι : E →L[ℝ] F} (c : CoverChart H a ι)
  [MeasurableSpace X] [BorelSpace X] [Nonempty X]
  (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]

/-- An energy equilibrium satisfies both pressure normalizations. -/
theorem equilibrium_pressures (x₀ : X) (heat : c.FrozenHeat)
    {z : E} (hz : z ∈ c.domain) (stat : (c.operator ν x₀ heat).velocity z = 0) :
    (c.operator ν x₀ heat).P z = (c.exponentialOperator ν x₀ heat).P z := by
  let sol := c.solvable_of_heat ν heat
  let G := c.poisson ν x₀ sol
  have balance : c.canonicalLog z = ι (G.pressure z) := sub_eq_zero.mp stat
  symm
  apply (c.exponential_pressure_iff ν x₀ sol hz (G.pressure z)).mpr
  refine ⟨c.pressure_lap ν x₀ sol hz,?_⟩
  rw [← balance]
  exact c.exponential_density_mass ν hz

/-- No choice of zero energy is needed in the agreement of pressures. -/
theorem shifted_equilibrium_pressures (x₀ : X) (heat : c.FrozenHeat)
    {z : E} (hz : z ∈ c.domain) (stat : (c.operator ν x₀ heat).velocity z = 0) (k : ℝ) :
    let w := z + k • c.unit
    w ∈ c.domain ∧ (c.operator ν x₀ heat).P w = (c.exponentialOperator ν x₀ heat).P w := by
  let d := c.changeGauge ν x₀ heat
  exact ⟨d.source.adm z hz k, (d.source.pressure z hz k).trans
    ((c.equilibrium_pressures ν x₀ heat hz stat).trans (d.target.pressure z hz k).symm)⟩

namespace ContinuationData

variable [CompleteSpace E] [CompleteSpace F] {c ν} (d : c.ContinuationData ν)
  (high : CoverModel.HigherData d.analysis)

include high in
/-- At any smooth cscK limit the pressure correction vanishes in the
initial gauge, including in the case of nonzero initial energy. -/
theorem restored_pressures {l : H} (hl : (c.family.u l).ConstantScalar) (k : ℝ) :
    let w := c.restored l k
    let x₀ := Classical.arbitrary X
    w ∈ c.domain ∧ (c.operator ν x₀ d.heat).P w = (c.exponentialOperator ν x₀ d.heat).P w := by
  apply c.shifted_equilibrium_pressures ν (Classical.arbitrary X) d.heat (c.mem_domain l) _ k
  have stat := high.stationary l (high.isCscK hl)
  apply d.analysis.data.realization.sep
  intro x
  exact (d.analysis.data.realization.velocity l x).trans ((stat x).trans (map_zero _).symm)

end ContinuationData
end PCF.Flow.CoverChart
