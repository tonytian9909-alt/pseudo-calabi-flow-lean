module

public import PCF.Dissipation.GradientClosure
public import Kahler.GradientTransport
import Kahler.DiscDbar
import Kahler.Dbar.WeightedDbarVolume
public import PCF.Dissipation.KineticVariation
public import PCF.Flow.FiniteTimeEstimates
public import Kahler.BallHessianSize
public import Kahler.LichnerowiczBound

/-! # Static spectral tests on the moving metrics

Both the scalar tests and the holomorphic directions are defined on
the original atlas. Compactness is used before imposing orthogonality.
The two affine segments in the Futaki calculation are independent
of the solution used in the variation formula.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow.CoverModel
open Kahler MeasureTheory Set PCF.Flow.ParabolicTheory PCF.ParabolicTheory.Stability

variable {H X κ E F Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] [Nonempty X] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ν : Measure (Fin n → ℂ)} [haar : ν.IsAddHaarMeasure]
  {P : PCF.ParabolicTheory.Poisson E Y} {ι : E →L[ℝ] F} {log : E → F}
  {c : CoverModel H a ν (P.evolution ι log)}

namespace HigherData
variable {r : c.Analysis} (d : HigherData r)

theorem velocity_orthogonal
    {l : H} (hl : IsCscK c.model d.obs l) (h : H) (v : a.Test4)
    (hv : v.val = c.model.flowSpeed h) (z : Direction c.family.u) :
    (c.family.u z.base).integratedAction ν (c.family.u h) z.potential.val v.val = 0 := by
  have reg (i : H) := c.smoothGeometry.background.of_represents
    (c.family.represents i) (c.smoothGeometry.smooth i)
  have rep (i : H) := (c.family.represents z.base).diff (c.family.represents i)
  have transport (i : H) := (rep i).gradientTransport a.cutoffs ν (reg _) (reg _)
    z.potential z.holomorphic
  refine ComplexCover.Potential.integratedAction_zero_of_cscK a.cutoffs ν
    (c := c.model.Rbar) (reg _) (reg _) (reg _) (rep l) (rep h)
    (transport l) (transport h) (fun x => (c.charts.scalar_intrinsic l x).symm.trans (hl x))
    v ?_
  intro x
  rw [hv]
  exact (c.charts.lapSpeed_scalar h x).trans
    (congrArg (c.model.Rbar - ·) (c.charts.scalar_intrinsic h x))

variable [CompleteSpace Y]

/-- Both error terms use the same positive waiting time. The test on
the closure comes from the limit of the spatial derivatives on the balls. -/
theorem compactGeometry (solve : BallDbar ν)
    {l : H} (hl : IsCscK c.model d.obs l) (tr : LCMA.TraceEstimate c.model.toFamily)
    (U : Set H) (hf : c.model.FBound U) (τ : ℝ) (ht : 0 < τ)
    (bound : UniformGeometry d.obs (interiorStates c.model U τ)) :
    letI := TopologicalSpace.induced c.coord inferInstance
    let K := closure (interiorStates c.model U τ)
    IsCompact K → Nonempty (CompactGeometry a.Test4 (Direction c.family.u) c.model d.obs K) := by
  let : TopologicalSpace H := TopologicalSpace.induced c.coord inferInstance
  intro K hc
  have fam := d.window_speed_family tr U hf τ ht
  let v : K → a.Test4 := fun h => ⟨c.model.flowSpeed h.val,
    fun i => (d.unitAtlas.smooth_of_family fam h i).of_le (by simp)⟩
  refine ⟨{ defect := fun h => (c.family.u h).hessianDefect (c.model.flowSpeed h)
            error := ?_
            zero := ?_
            rayleigh := gradientTests c.family.u ν K
            spectrum := ⟨gradientTests_nonneg _ _ _, gradientTests_normalize _ _ _,
              d.spectral_compact solve bound hc, gradientTests_kernel _ _ _⟩
            test := v
            admissible := ?_
            energy := fun _ => rfl
            variation := fun _ sol _ pos _ => r.kinetic_variation sol pos }⟩
  · apply continuousOn_iff_continuous_domRestrict.mpr
    exact d.unitAtlas.continuous_hessianDefect
      (b := fun h : K => c.family.u h.val) (v := fun h => c.model.flowSpeed h.val)
      (D := {h : K | h.val ∈ interiorStates c.model U τ}) (d.total_family bound) fam
  · intro h _ crit
    have zero : c.model.flowSpeed h = 0 := funext (d.stationary h crit)
    rw [zero, ComplexCover.Potential.hessianDefect_zero]
  · intro h
    exact ⟨c.charts.speed_zero ν (haar := haar) c.mean c.centered h.val,
      d.velocity_orthogonal hl _ (v h) rfl⟩

/-- The spectral estimates apply to every compact regularized family.
The unit radius is just an upper cap on the restart radius. -/
theorem localSpectra (e : c.Estimates) :
    letI := TopologicalSpace.induced c.coord inferInstance
    ∀ l, IsCscK c.model d.obs l → Nonempty
      (LocalSpectrum a.Test4 (Direction c.family.u) c.model d.obs c.coord l) := by
  let : TopologicalSpace H := TopologicalSpace.induced c.coord inferInstance
  intro l hl
  refine ⟨⟨1, one_pos, ?_⟩⟩
  intro U hf τ ht S bound hc _ _
  have solve : BallDbar ν := by
    by_cases one : n = 1
    · exact ballDbar_curve ν (by simpa using one)
    exact ((e.spatial one).dbar.dbarL2.changeHaar ν).ballDbar (by simpa using c.dim)
  exact d.compactGeometry solve hl (traceEstimate r (e.resolventEstimates r))
    U hf τ ht bound hc

end HigherData
end PCF.Flow.CoverModel
