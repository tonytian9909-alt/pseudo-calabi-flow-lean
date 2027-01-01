module

public import LCMA.SmoothFamily
public import LCMA.MixedEstimates

/-! # Uniform weak estimates for arbitrary smooth metrics in one class -/
@[expose] public section
namespace LCMA
open Kahler Kahler.ComplexCover MeasureTheory

variable {κ X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] {n : ℕ} {a : ComplexCover (Fin n) κ X}
  (b : a.Potential) (w : a.Partition) (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]

/-- One choice of constants before the potential, the solution, the
right hand side and the scale. The bounds are on ρ itself. -/
def UniformWeakEstimates {ι : Type*} [Fintype ι] [DecidableEq ι] {a : ComplexCover ι κ X}
    (b : a.Potential) (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure] : Prop :=
  ∀ l Λ : ℝ, 0 < l → l ≤ Λ → ∃ s : ModulusConstants,
    ∀ g : b.SameClass, g.val.Smooth →
      (∀ x, l ≤ Real.exp (b.ratio g.val x) ∧ Real.exp (b.ratio g.val x) ≤ Λ) →
        MixedEstimates w ν g s Λ

theorem SmoothClass.regularity
    (hd : b.BackgroundDistance) (hb : b.Smooth) (hn : 0 < n)
    (pi : UniformMovingPoincare (b.energyFamily w ν))
    (sob : UniformMovingSobolev n (b.energyFamily w ν))
    (osc : PotentialOscillation b) (spatial : n ≠ 1 → SpatialInputs a)
    (aux : n ≠ 1 → b.AffineMA)
    {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (poisson : ∀ i : SmoothClass b, SlicePoisson i.val E Y) :
    UniformWeakEstimates b w ν := by
  have est := estimates b w ν hd hb hn pi sob osc spatial aux
    (fun _ i => slicePoisson_tests w ν (poisson i))
  intro l Λ hl _
  obtain ⟨s,cap⟩ := est.uniformBounds w ν poisson pi hd (fun _ => rfl) (fun _ _ => rfl)
    (logCap l Λ) (logCap_nonneg l Λ)
  refine ⟨s,fun g sm bound => ?_⟩
  have both := cap ⟨g,sm⟩ (fun x => abs_le_logCap hl (bound x).1 (bound x).2)
  exact both.mixedEstimates fun x => (bound x).2

end LCMA
