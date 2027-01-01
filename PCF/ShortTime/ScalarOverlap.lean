module

public import PCF.ShortTime.GeometricUniqueness
import Mathlib.Analysis.Calculus.TangentCone.Real

/-! # Forward uniqueness of smooth scalar solutions on a common interval

A closed interval from the initial time to any later comparison time
suffices for the lift to the strong spaces. Thus the common interval
may be open at the far endpoint, unbounded or even a singleton.
-/
@[expose] public section
namespace PCF.Flow
open Kahler MeasureTheory Set
open scoped ContDiff

theorem ScalarFlowAt.mono {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {a : ComplexCover ι κ X}
    {b : a.Potential} {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure]
    {U : ℝ → X → ℝ} {t : ℝ} {I J : Set ℝ}
    (h : ScalarFlowAt b ν U t I) (sub : J ⊆ I) : ScalarFlowAt b ν U t J := by
  obtain ⟨u,rep,Q,reg,eq,mean,vel⟩ := h
  exact ⟨u,rep,Q,reg,eq,mean,fun x => (vel x).mono sub⟩

namespace CoverChart
variable {H X κ E F : Type*} [MetricSpace X] [CompactSpace X] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ι : E →L[ℝ] F} (c : CoverChart H a ι)
  [MeasurableSpace X] [BorelSpace X] [Nonempty X]
  (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]

/-- A common initial potential determines both paths for all nonnegative
times in the interval. No choice of pressure or of strong lifts is prescribed. -/
theorem unique_scalar_on (hb : c.family.b.Smooth) (heat : c.FrozenHeat)
    (I : Set ℝ) (cv : Convex ℝ I) (zero : 0 ∈ I)
    {U V : ℝ → X → ℝ} (start : U 0 = V 0)
    (regU : ∀ i, ContDiffOn ℝ ∞ (fun z : ℝ × (Fin n → ℂ) => U z.1 (a.e i z.2))
      (I ×ˢ (a.e i).source))
    (eqU : ∀ t ∈ I, ScalarFlowAt c.family.b ν U t I)
    (regV : ∀ i, ContDiffOn ℝ ∞ (fun z : ℝ × (Fin n → ℂ) => V z.1 (a.e i z.2))
      (I ×ˢ (a.e i).source))
    (eqV : ∀ t ∈ I, ScalarFlowAt c.family.b ν V t I) : EqOn U V (I ∩ Ici 0) := by
  rintro t ⟨ht,nonneg⟩
  rcases (mem_Ici.mp nonneg).eq_or_lt with rfl | pos
  · exact start
  have sub : Icc 0 t ⊆ I := cv.ordConnected.out zero ht
  obtain ⟨u,solU,valU⟩ := c.lift_scalarFlow hb (convex_Icc _ _) (uniqueDiffOn_Icc pos)
    (V := U) (fun i => (regU i).mono (prod_mono sub Subset.rfl))
    (fun s hs => (eqU s (sub hs)).mono sub)
  obtain ⟨v,solV,valV⟩ := c.lift_scalarFlow hb (convex_Icc _ _) (uniqueDiffOn_Icc pos)
    (V := V) (fun i => (regV i).mono (prod_mono sub Subset.rfl))
    (fun s hs => (eqV s (sub hs)).mono sub)
  have h₀ := left_mem_Icc.mpr pos.le
  have init : u 0 = v 0 := c.coordinates.injective (c.lower.sep _ _ fun x =>
    (valU 0 h₀ x).trans ((congrFun start x).trans (valV 0 h₀ x).symm))
  obtain ⟨p⟩ := ‹Nonempty X›
  have same := (c.cauchy ν p heat).ready.unique ((c.evolves_iff ν p heat _ _).mp solU)
    ((c.evolves_iff ν p heat _ _).mp solV) init
  have endpt := right_mem_Icc.mpr pos.le
  funext x
  rw [← valU t endpt x, ← valV t endpt x, same endpt]

end CoverChart
end PCF.Flow
