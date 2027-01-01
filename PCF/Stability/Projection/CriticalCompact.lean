module

public import PCF.Flow.ConvergenceObservables
import Mathlib.Tactic.Linarith

/-! # Compact families of cscK states from a density bound

The stationary solution realizes each critical state inside a common
time window. Interior regularization thus needs no initial derivative
bounds. On the resulting compact enclosure the zero set of dissipation
cuts out the critical states in the strong topology.
-/
@[expose] public section
namespace PCF.Flow
open Set Kahler MeasureTheory

variable {H X E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace ParabolicTheory.Realization
variable {m : Model H X} {A : PCF.ParabolicTheory.Operator E F} (r : Realization m A)

include r

/-- The regularity of the constant trajectory follows from the same
strong-to-smooth identification used for the Cauchy problem. -/
theorem solution_const {h : H} (stat : ∀ x, speed m h x = 0) (T : ℝ) :
    m.Solution (fun _ => h) (Ico 0 T) := by
  have zero : A.velocity (r.coord h) = 0 :=
    r.sep _ _ fun x => (r.velocity h x).trans ((stat x).trans (map_zero _).symm)
  have strong : A.Solution (fun _ => r.coord h) (Ico 0 T) := by
    refine ⟨continuousOn_const,fun _ _ => r.adm h,fun t _ => ?_⟩
    rw [zero]
    exact hasDerivWithinAt_const _ _ _
  have sm := (r.data.ofStrong h _ _ rfl strong (fun _ _ => r.data.zero h)).2
  refine ⟨?_,fun t _ x => ?_⟩
  · simpa only [Function.comp_def,r.data.left h] using sm
  · change HasDerivWithinAt (fun _ => m.potential h x) (speed m h x) (Ico 0 T) t
    rw [stat x]
    exact hasDerivWithinAt_const _ _ _

theorem interiorStates_eq {U : Set H} (stat : ∀ h ∈ U, ∀ x, speed m h x = 0)
    {τ : ℝ} (ht : 0 < τ) : interiorStates m U τ = U := by
  apply Subset.antisymm
  · rintro _ ⟨φ,I,s,t,_,hw,_,into,rfl⟩
    exact into ⟨(le_add_of_nonneg_right ht.le).trans hw.1,hw.2⟩
  · intro h hh
    exact ⟨_,_,0,τ,r.solution_const (stat h hh) (0 + 2*τ),⟨by rw [zero_add],by linarith⟩,
      Subset.rfl,fun _ _ => hh,rfl⟩

end ParabolicTheory.Realization

namespace CoverModel.HigherData
open PCF.Flow.ParabolicTheory

variable {κ Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] [Nonempty X] [Fintype κ] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [CompleteSpace E] [CompleteSpace F] [CompleteSpace Y]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ν : Measure (Fin n → ℂ)} [ν.IsAddHaarMeasure]
  {P : PCF.ParabolicTheory.Poisson E Y} {ι : E →L[ℝ] F} {log : E → F}
  {c : CoverModel H a ν (P.evolution ι log)} {r : c.Analysis} (d : HigherData r)
  (tr : LCMA.TraceEstimate c.model.toFamily) {U : Set H} (bound : c.model.FBound U)
  (crit : ∀ h ∈ U, IsCscK c.model d.obs h)

include d crit in
theorem critical_interior : interiorStates c.model U 1 = U :=
  r.data.realization.interiorStates_eq (fun h hh => d.stationary h (crit h hh)) one_pos

include d tr bound crit

/-- A common log-density bound gives one ellipticity bound and, for
each derivative order, a common bound on the entire critical family. -/
theorem uniform_critical : UniformGeometry d.obs U := by
  have geo := from_density r.criterion tr d.higher U bound 1 one_pos
  rwa [d.critical_interior crit] at geo

theorem compact_critical :
    letI := TopologicalSpace.induced c.coord inferInstance
    ∃ L, IsCompact L ∧ U ⊆ L ∧ ∀ h ∈ L, IsCscK c.model d.obs h := by
  let := TopologicalSpace.induced c.coord inferInstance
  have reg : U ⊆ regular c.model := by
    rw [← d.critical_interior crit]
    exact regular_region one_pos
  obtain ⟨K,hK,sub,cont⟩ := d.compact_families U reg (d.uniform_critical tr bound crit)
  let := isCompact_iff_compactSpace.mp hK
  have zero : IsClosed {x : K | d.obs.diss x.val = 0} :=
    isClosed_eq (continuousOn_iff_continuous_domRestrict.mp cont) continuous_const
  refine ⟨_,zero.isCompact.image continuous_subtypeVal,?_,?_⟩
  · exact fun h hh => ⟨⟨h,sub hh⟩,(d.critical h).mpr (crit h hh),rfl⟩
  · rintro _ ⟨h,hh,rfl⟩
    exact (d.critical _).mp hh

end CoverModel.HigherData
end PCF.Flow
