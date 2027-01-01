module

public import PCF.Flow.CoverModel
public import Kahler.HolderSpaces.LittleAlgebra
public import Kahler.HolderSpaces.LittleCompact
public import PCF.Equation.Poisson.PoissonSource

/-! # A common pair of function spaces

At each potential split the low norm space into the projected Poisson
range and one scalar. Use the same inclusion, evaluators and Laplacian
for the original short-time problem and for both LCMA resolvents.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow.CoverModel
open Kahler MeasureTheory Set Function
open scoped ContDiff

variable {H X κ E F Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] [Nonempty X] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ν : Measure (Fin n → ℂ)} [ν.IsAddHaarMeasure]
  {P : PCF.ParabolicTheory.Poisson E Y} {ι : E →L[ℝ] F} {log : E → F}
  {c : CoverModel H a ν (P.evolution ι log)}

/-- Only spatial data, before imposing the pressure equation. -/
structure Laplacian (c : CoverFields H a (P.evolution ι log)) where
  split : H → F ≃L[ℝ] Y × ℝ
  lap : ∀ h v x, c.ev x ((split h).symm (P.lap (c.coord h) v,0)) =
    (c.family.u h).laplacian (fun y => c.ev y (ι v)) x

/-- Green's identity selects the zero-mean representative. Its constant
is the background mean scalar curvature by invariance of the Ricci trace. -/
def of_projection (f : CoverFields H a (P.evolution ι log)) (l : Laplacian f)
    (source : ∀ h, ∃ k : ℝ, ∀ x, f.ev x ((l.split h).symm (P.rhs (f.coord h),0)) =
      (f.family.frame h x).traceRicci - k)
    (smooth : f.toCoverChart.SmoothGeometry) :
    CoverModel H a ν (P.evolution ι log) where
  toCoverFields := f
  smoothGeometry := smooth
  poisson := P.cover_poisson_of_projection f.family ι log f.coord f.ev f.adm
    l.split l.lap ν f.regular source
    (fun h => (f.family.represents h).mean_traceRicci a.cutoffs ν f.background)

/-- The projected solver uses the very splitting checked before
imposing the pressure equation. -/
abbrev Spaces (c : CoverModel H a ν (P.evolution ι log)) := Laplacian c.toCoverFields

section
variable (c)

omit [Nonempty X] in
theorem represents_twice (f : X → ℝ) (hf : a.Twice f) : ∃ y, ∀ x, c.ev x y = f x := by
  obtain ⟨_,h⟩ := ComplexCover.lipschitz_of_chartBiLip c.distance.chartBiLip f hf
  exact c.lower.represents h

/-- Multiply by the reciprocal volume ratio in the unprojected scalar space. -/
def weight (h : H) : F →L[ℝ] F :=
  let r := c.lower.equiv
  r.symm.toContinuousLinearMap.comp
    ((Little.mul (Little.exp (-(r (log (c.coord h)))))).comp r.toContinuousLinearMap)

theorem weight_apply (h : H) (x : X) (f : F) :
    c.ev x (c.weight h f) = Real.exp (-c.model.F h x) * c.ev x f := by
  change c.lower.ev x (c.lower.equiv.symm
    (Little.mul (Little.exp (-(c.lower.equiv (log (c.coord h))))) (c.lower.equiv f))) = _
  rw [c.lower.ev_symm, Little.ev_mul, Little.ev_exp, map_neg]
  exact congrArg (fun z => Real.exp (-z) * c.ev x f) (c.density h x)

end

namespace Spaces
variable [CompleteSpace E] (s : c.Spaces) (unit : ∀ x, c.ev x (ι P.one) = 1)

def realization (unit : ∀ x, c.ev x (ι P.one) = 1) (h : H) : Shifted.Realization (c.family.u h) (fun _ => 1)
    (P.lap (c.coord h)) P.one where
  J := (s.split h).toContinuousLinearMap.comp ι
  compact := c.compact_inclusion.clm_comp _
  ev x := (c.ev x).comp (s.split h).symm.toContinuousLinearMap
  sep := by
    intro v hv
    apply (show Injective ι from c.injective)
    apply c.sep
    intro x
    simpa using hv x
  unit x := by simp [unit]
  regular v := by simpa using! c.regular v
  lap v x := by simpa using s.lap h v x
  data f hf := by
    obtain ⟨y, hy⟩ := c.represents_twice f hf
    exact ⟨s.split h y, fun x => by simpa using hy x⟩

def projected (unit : ∀ x, c.ev x (ι P.one) = 1) (h : H) : LCMA.SlicePoisson (c.slice h) E Y :=
  P.slicePoissonOfLaplacian (c.adm h) (s.realization unit h)
    ((s.split h).toContinuousLinearMap.comp
      ((c.weight h).comp (s.split h).symm.toContinuousLinearMap))
    (fun x y => by simpa [realization] using! c.weight_apply h x ((s.split h).symm y))

include s unit in
theorem resolvent [CompleteSpace Y]
    (est : LCMA.CoverEstimates c.model.toFamily c.slice) :
    LCMA.CoverResolvent c.model.toFamily c.slice :=
  est.resolvent a.cutoffs ν (s.projected unit) (fun _ => rfl) (fun _ _ => rfl)

end Spaces
end PCF.Flow.CoverModel
