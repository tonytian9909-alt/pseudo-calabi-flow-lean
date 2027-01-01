module

public import PCF.Continuation.CoverAnalysis
public import PCF.C0Estimate.CoverDensityMoments

/-! # Continuity of Mabuchi energy in the restart coordinates

Only the uniform topology is needed for both the potential and the
logarithmic density. In particular there is no convergence assumption
on derivatives of the density in these coordinates.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow.CoverModel
open Kahler MeasureTheory Set Filter
open scoped Topology

variable {H X κ E F Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] [Nonempty X] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ν : Measure (Fin n → ℂ)} [haar : ν.IsAddHaarMeasure]
  {P : PCF.ParabolicTheory.Poisson E Y} {ι : E →L[ℝ] F} {log : E → F}
  {c : CoverModel H a ν (P.evolution ι log)}

variable [CompleteSpace E] [CompleteSpace F]

namespace Analysis
variable (r : c.Analysis)

include r in
/-- Restrict the full K-energy to the normalized endpoints. The
interpolating segment is allowed to leave this slice. -/
theorem mabuchi_formula : c.charts.MabuchiFormula ν (haar := haar) :=
  mabuchi_of_normalized r.normalized

include r in
theorem mabuchi_continuous :
    letI := TopologicalSpace.induced c.coord inferInstance
    Continuous c.model.mabuchi := by
  let : TopologicalSpace H := TopologicalSpace.induced c.coord inferInstance
  have coord : Continuous c.coord := continuous_induced_dom
  have L : Continuous (log ∘ c.coord) :=
    c.smoothLog.continuousOn.comp_continuous coord c.adm
  let eval (f : H → F) (hf : Continuous f) : C(H × X,ℝ) :=
    ⟨fun p => c.ev p.2 (f p.1), (c.continuous_ev.comp continuous_snd).clm_apply
      (hf.comp continuous_fst)⟩
  let density := (eval _ L).curry
  have ent : Continuous c.model.entropy := by
    refine ((WeightedAverage.moment_smooth (c.family.b.probability ν)).continuous.comp
      (density.continuous.prodMk density.continuous)).congr ?_
    intro h
    change (∫ x, Real.exp (c.ev x (log (c.coord h))) * c.ev x (log (c.coord h))
      ∂c.family.b.probability ν) = _
    simp_rw [show ∀ x, c.ev x (log (c.coord h)) = c.model.F h x from c.density h]
    rfl
  have pot : Continuous (Function.uncurry c.model.potential) :=
    (eval _ (ι.continuous.comp coord)).continuous.congr
      (fun p => c.potential p.1 p.2)
  have twist : Continuous (fun h => c.model.entropy h - c.model.mabuchi h) := by
    refine continuousOn_univ.mp ?_
    exact ComplexCover.Potential.ricciPrimitive_continuous a.cutoffs ν
      c.family.represents (r.mabuchi_formula.difference (haar := haar)) pot.continuousOn
  exact (ent.sub twist).congr fun _ => sub_sub_cancel _ _

end Analysis
end PCF.Flow.CoverModel
