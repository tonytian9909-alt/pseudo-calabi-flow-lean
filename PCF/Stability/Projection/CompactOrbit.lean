module

public import PCF.Stability.Projection.CriticalCompact
public import PCF.Stability.Projection.OrbitDensityBound
public import PCF.Properness.CoverRigidity

/-! # Compact covers of bounded orbits of critical states

The radius uses the Darvas pseudometric. The compact enclosure is first
constructed in the strong restart topology, then mapped to continuous
potentials with the uniform topology. Uniqueness up to automorphisms is
only used to put the limits back on the original orbit.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow.CoverModel
open Kahler MeasureTheory Set PCF.Flow.ParabolicTheory

variable {H X κ E F Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ν : Measure (Fin n → ℂ)} [haar : ν.IsAddHaarMeasure]

section Potential
variable {A : PCF.ParabolicTheory.Operator E F} (c : CoverModel H a ν A)

def potentialMap (h : H) : C(X,ℝ) :=
  ⟨c.family.φ h, (c.continuous_ev.clm_apply (continuous_const (y := A.ι (c.coord h)))).congr
    (c.potential h)⟩

theorem continuous_potentialMap :
    letI := TopologicalSpace.induced c.coord inferInstance
    Continuous c.potentialMap := by
  let := TopologicalSpace.induced c.coord inferInstance
  have cc : Continuous c.coord := continuous_induced_dom
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact ((c.continuous_ev.comp continuous_snd).clm_apply
    (A.ι.continuous.comp (cc.comp continuous_fst))).congr fun z => c.potential z.1 z.2

end Potential

namespace HigherData
variable [Nonempty X] [CompleteSpace E] [CompleteSpace F]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {P : PCF.ParabolicTheory.Poisson E Y} {ι : E →L[ℝ] F} {log : E → F}
  {c : CoverModel H a ν (P.evolution ι log)} {r : c.Analysis}
  (d : HigherData r) {base l : H}

/-- Naturality of the speed preserves the critical locus. -/
theorem smul_isCscK {G : Type*} [Group G] [MulAction G H] (p : c.Pullback G base)
    (hl : IsCscK c.model d.obs l) (g : G) : IsCscK c.model d.obs (g • l) := by
  apply (c.charts.speed_zero_iff_scalar ν (haar := haar) c.mean c.centered r.poincare _).mp
  rw [p.velocity]
  exact fun x => d.stationary l hl (p.pre g x)

variable [CompleteSpace Y] [PseudoMetricSpace H] [MulAction a.Aut₀ H]
  (e : c.Estimates) (act : c.Action a.Aut₀ base) (hl : IsCscK c.model d.obs l)

include e act hl

/-- For a fixed cscK representative the bounds at every order are
uniform over the group elements satisfying the displacement constraint. -/
theorem uniform_orbit (z : H) (D : ℝ) :
    UniformGeometry d.obs {x | (∃ g : a.Aut₀, g • l = x) ∧ dist z x ≤ D} := by
  apply d.uniform_critical (traceEstimate r (e.resolventEstimates r))
    (act.orbit_fBound_at e r l z D)
  rintro _ ⟨⟨g,rfl⟩,_⟩
  exact d.smul_isCscK act.toPullback hl g

theorem compact_orbit (pre : ∀ g x, act.pre g x = g⁻¹ • x)
    (rigid : Kahler.External.CscKUniquenessIn c.family.b) (z : H) (D : ℝ) :
    ∃ K : Set C(X,ℝ), IsCompact K ∧
      (∀ v ∈ K, ∃ g : a.Aut₀, c.family.φ (g • l) = ⇑v) ∧
      ∀ h : H, (∃ g : a.Aut₀, g • l = h) → dist z h ≤ D → ∃ v ∈ K, ⇑v = c.family.φ h := by
  have bound := act.orbit_fBound_at e r l z D
  have tr := traceEstimate r (e.resolventEstimates r)
  let := TopologicalSpace.induced c.coord inferInstance
  obtain ⟨L,compact,sub,crit⟩ := d.compact_critical tr bound (by
    rintro _ ⟨⟨g,rfl⟩,_⟩
    exact d.smul_isCscK act.toPullback hl g)
  refine ⟨c.potentialMap '' L,compact.image c.continuous_potentialMap,?_,?_⟩
  · rintro _ ⟨h,hh,rfl⟩
    obtain ⟨g,hg⟩ := d.orbit act.toPullback pre rigid (crit h hh) l hl
    exact ⟨g,congrArg c.family.φ hg⟩
  · exact fun h mem rad => ⟨_,⟨h,sub ⟨mem,rad⟩,rfl⟩,rfl⟩

end HigherData
end PCF.Flow.CoverModel
