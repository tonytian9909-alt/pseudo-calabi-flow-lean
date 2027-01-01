module

public import PCF.Flow.CoverModel
public import Kahler.FixedPullback

/-! # Regularity of the affine action on potentials

A fixed spatial map acts by compatible bounded affine maps on the two
coordinate spaces. Time derivatives in the weaker space therefore pass
through the action on any time set. Joint regularity is checked locally.
-/
@[expose] public section
namespace PCF.Flow
open Kahler MeasureTheory Set

variable {H X κ E F : Type*} [MetricSpace X] [CompactSpace X] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {σ : X → X} {f : H → H} {v : H}

theorem CoverChart.affine_transform {ι : E →L[ℝ] F} (c : CoverChart H a ι)
    (hol : a.MapsHolomorphically σ)
    (pot : ∀ h x, c.family.φ (f h) x = c.family.φ v x + c.family.φ h (σ x)) :
    ∃ (T : E →L[ℝ] E) (S : F →L[ℝ] F),
      (∀ h, c.coord (f h) = c.coord v + T (c.coord h)) ∧
      (∀ u, ι (T u) = S (ι u)) ∧ (∀ w x, c.ev x (S w) = c.ev (σ x) w) := by
  obtain ⟨T,S,commute,val⟩ := c.coordinates.fixed_pullback hol c.distance.chartBiLip
  refine ⟨T,S,fun h => ?_,commute,val⟩
  apply c.coordinates.injective
  apply c.lower.sep
  intro x
  change c.ev x (ι (c.coord (f h))) = c.ev x (ι (c.coord v + T (c.coord h)))
  rw [map_add,map_add,commute,c.potential,c.potential,pot,val,c.potential]

namespace CoverModel
variable [MeasurableSpace X] [BorelSpace X] {ν : Measure (Fin n → ℂ)} [ν.IsAddHaarMeasure]
  {A : PCF.ParabolicTheory.Operator E F} (c : CoverModel H a ν A) (hol : a.MapsHolomorphically σ)
  (pot : ∀ h x, c.family.φ (f h) x = c.family.φ v x + c.family.φ h (σ x))

include hol pot

theorem continuous_transform :
    letI := TopologicalSpace.induced c.coord inferInstance
    Continuous f := by
  let := TopologicalSpace.induced c.coord inferInstance
  obtain ⟨T,_,eq,_,_⟩ := c.affine_transform hol pot
  have coord : Continuous c.coord := continuous_induced_dom
  exact continuous_induced_rng.mpr ((continuous_const.add (T.continuous.comp coord)).congr
    (fun h => (eq h).symm))

theorem smooth_transform {φ : ℝ → H} {I : Set ℝ} (s : c.smooth φ I) :
    c.smooth (f ∘ φ) I := by
  obtain ⟨T,S,eq,commute,_⟩ := c.affine_transform hol pot
  refine ⟨?_,?_,fun i => ?_⟩
  · exact (continuousOn_const.add (T.continuous.comp_continuousOn s.1)).congr
      fun _ _ => eq _
  · refine ((differentiableOn_const (A.ι (c.coord v))).add
      (S.differentiable.comp_differentiableOn s.2.1)).congr ?_
    intro t _
    simp only [Pi.add_apply,Function.comp_apply,eq,map_add,commute]
  · have base := ((c.family.represents v).smooth i).comp
      (contDiffOn_snd (s := interior I ×ˢ (a.e i).source)) (fun _ hz => hz.2)
    have joint := hol.joint_closed (k := 4) (by simp)
      (u := c.family.φ ∘ φ) s.2.2 i
    exact (base.add joint).congr fun _ _ => pot _ _

end CoverModel
end PCF.Flow
