module

public import PCF.Continuation.CoverAnalysis
public import PCF.Dissipation.CoverStationary
public import Kahler.ScalarFamily
import Kahler.WeightedAverage

/-! # Dissipation on a family with a dense set of regular states

Green's formula exchanges the spatial derivatives of the velocity for
the scalar curvature. Only the potentials need uniform high derivatives
on the dense subset. The normalized velocity uses continuity of the
short-time operator in the strong coordinates, including at the limits.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow.CoverModel
open Kahler MeasureTheory Set

variable {H X κ E F A : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] [Nonempty X] [Fintype κ] [TopologicalSpace A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ν : Measure (Fin n → ℂ)} [haar : ν.IsAddHaarMeasure]
  {D : Set A} {g : A → H}

section Family
variable {G : PCF.ParabolicTheory.Operator E F} (c : CoverModel H a ν G)

theorem continuous_scalar (atlas : a.UnitAtlas)
    (fam : ∀ i, BallFamily D (fun p => a.localScalar (c.family.φ (g p)) i)) :
    Continuous (fun p : A × X => c.charts.scalar (g p.1) p.2) := by
  have total := atlas.total_family c.smoothGeometry.background
    (fun p => c.family.represents (g p)) fam
  exact atlas.continuous_scalar (s := fun p => c.charts.scalar (g p)) total
    (fun p _ _ hy => c.charts.scalar_chart (g p) hy)

omit [Nonempty X] in
theorem continuous_family_F (coord : Continuous (c.coord ∘ g)) :
    Continuous (fun p : A × X => c.family.F (g p.1) p.2) := by
  have L := c.smoothLog.continuousOn.comp_continuous coord (fun p => c.adm (g p))
  exact ((c.continuous_ev.comp continuous_snd).clm_apply (L.comp continuous_fst)).congr
      (fun p => c.density (g p.1) p.2)

/-- The quantity being integrated may itself depend on the parameter. -/
theorem continuous_moving_integral (coord : Continuous (c.coord ∘ g))
    {f : A → X → ℝ} (hf : Continuous (Function.uncurry f)) :
    Continuous (fun p => ∫ x, f p x ∂(c.family.u (g p)).probability ν) := by
  let density : C(A × X, ℝ) := ⟨fun p => c.family.F (g p.1) p.2,
    c.continuous_family_F coord⟩
  let field : C(A × X, ℝ) := ⟨Function.uncurry f, hf⟩
  refine ((WeightedAverage.moment_smooth (c.family.b.probability ν)).continuous.comp
    (density.curry.continuous.prodMk field.curry.continuous)).congr ?_
  intro p
  exact (c.family.movingIntegral ν (g p) (f p)).symm

theorem continuous_calabi (atlas : a.UnitAtlas)
    (fam : ∀ i, BallFamily D (fun p => a.localScalar (c.family.φ (g p)) i))
    (coord : Continuous (c.coord ∘ g)) :
    Continuous (fun p => c.charts.calabi ν (haar := haar) (g p)) :=
  c.continuous_moving_integral coord (f := fun p x => (c.charts.scalar (g p) x - c.model.Rbar)^2)
    (((c.continuous_scalar atlas fam).sub (continuous_const (y := c.model.Rbar))).pow 2)

end Family

namespace Analysis
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [CompleteSpace E] [CompleteSpace F] [CompleteSpace Y]
  {P : PCF.ParabolicTheory.Poisson E Y} {ι : E →L[ℝ] F} {log : E → F}
  {c : CoverModel H a ν (P.evolution ι log)} (r : c.Analysis)

include r

theorem continuous_flowSpeed (coord : Continuous (c.coord ∘ g)) :
    Continuous (fun p : A × X => c.model.flowSpeed (g p.1) p.2) := by
  have speed := r.theory.smooth.continuousOn.comp_continuous coord (fun p => c.adm (g p))
  exact ((c.continuous_ev.comp continuous_snd).clm_apply (speed.comp continuous_fst)).congr
    (fun p => r.data.realization.velocity (g p.1) p.2)

/-- No uniform pressure estimate on the parameter closure is needed. -/
theorem continuous_diss (atlas : a.UnitAtlas)
    (fam : ∀ i, BallFamily D (fun p => a.localScalar (c.family.φ (g p)) i))
    (coord : Continuous (c.coord ∘ g)) :
    Continuous (fun p => c.charts.diss ν (haar := haar) (g p)) := by
  have ct := c.continuous_moving_integral coord
    (f := fun p x => c.model.flowSpeed (g p) x * (c.model.Rbar - c.charts.scalar (g p) x))
    ((r.continuous_flowSpeed coord).mul (continuous_const.sub (c.continuous_scalar atlas fam)))
  refine ct.neg.congr fun p => ?_
  refine Eq.trans ?_ ((c.family.u (g p)).pairing_self a.cutoffs ν (c.charts.smoothSpeed (g p)))
  apply congrArg Neg.neg
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  exact congrArg (c.model.flowSpeed (g p) x * ·) (c.charts.lapSpeed_scalar (g p) x).symm

end Analysis
end PCF.Flow.CoverModel
