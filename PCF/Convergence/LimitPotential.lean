module

public import PCF.Equation.Charts.CoverSlice
public import Kahler.UnitClosure
import Mathlib.Analysis.Matrix.Order

/-! # Recovering normalized potentials at limits of smooth families

A uniform lower bound in the charts on the unit balls suffices.
Changes of coordinates transfer strict positivity at the limit, so
no uniform comparison outside these balls is needed.
-/
@[expose] public section
namespace PCF.Flow
open Kahler MeasureTheory Set Metric
open scoped Matrix.Norms.Operator ComplexOrder

variable {H X κ E F Y Z : Type*} [MetricSpace X] [CompactSpace X] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ι : E →L[ℝ] F}
  [TopologicalSpace Z] {D : Set Z} {v : Z → E}

theorem CoverChart.positive_limit (c : CoverChart H a ι) (w : a.UnitAtlas)
    (dense : Dense D) (cv : Continuous v)
    {L : Matrix (Fin n) (Fin n) ℂ} (hL : L.PosDef)
    (low : ∀ z ∈ D, ∀ i x, ∀ hx : x ∈ ball 0 1,
      (c.metric ⟨i,x,w.inside i (ball_subset_closedBall hx)⟩ (v z) - L).PosSemidef)
    (z : Z) : v z ∈ c.domain := by
  apply w.positive c.family.b (c.coordinates.regular (v z))
  intro i x hx
  let s : Site a := ⟨i,x,w.inside i (ball_subset_closedBall hx)⟩
  have closed : IsClosed {p | (c.metric s (v p) - L).PosSemidef} :=
    isClosed_setOfPred_posSemidef.preimage
      (((c.continuous_metric s).comp cv).sub continuous_const)
  have atz : (c.metric s (v z) - L).PosSemidef :=
    closure_minimal (fun p hp => low p hp i x hx) closed (dense z)
  have pos := hL.add_posSemidef atz
  rw [add_sub_cancel, c.metric_split] at pos
  exact pos

namespace CoverModel
variable [MeasurableSpace X] [BorelSpace X] [Nonempty X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace E] [CompleteSpace F]
  {ν : Measure (Fin n → ℂ)} [haar : ν.IsAddHaarMeasure]
  {P : PCF.ParabolicTheory.Poisson E Y} {log : E → F}
  {c : CoverModel H a ν (P.evolution ι log)}

theorem SliceGeometry.recover_limits (s : c.SliceGeometry) (dense : Dense D)
    (cv : Continuous v) (pos : ∀ z, v z ∈ c.domain)
    (sm : ∀ z, a.SmoothScalar (fun x => c.ev x (ι (v z))))
    (realized : ∀ z ∈ D, ∃ h, v z = c.coord h) :
    ∀ z, c.coord (c.state (v z)) = v z := by
  have adm (z) : v z ∈ P.U := c.domain_eq.symm.subset (pos z)
  have cont : Continuous (c.energy ∘ v) := c.extension.choose_spec.1.comp_continuous cv adm
  have zero : EqOn (c.energy ∘ v) (fun _ => 0) D := by
    intro z hz
    obtain ⟨h,e⟩ := realized z hz
    rw [Function.comp_apply,e,c.energy_eq]
    exact s.normalized h
  intro z
  exact s.recover (adm z) (c.regular_of_smooth s.unit ((c.pos _).mp (adm z)) (sm z))
    (zero.closure cont continuous_const (dense z))

end CoverModel
end PCF.Flow
