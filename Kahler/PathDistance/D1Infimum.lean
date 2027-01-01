module

public import Kahler.PathDistance.D1Path

/-! # Infimum over a single smooth curve as in Darvas, §1.1 -/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open MeasureTheory

variable {I κ X : Type*} [Fintype I] [DecidableEq I] [MetricSpace X]
  [Fintype κ] [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover I κ X} (b : a.Potential)
  (ν : Measure (I → ℂ)) [ν.IsAddHaarMeasure] {f g : X → ℝ}

def smoothDistance (f g : X → ℝ) := sInf {r | b.darvasEdge ν f g r}

omit [CompactSpace X] [Nonempty X] in
theorem smoothDistance_le {r : ℝ} (edge : b.darvasEdge ν f g r) :
    b.smoothDistance ν f g ≤ r := by
  refine csInf_le ⟨0, ?_⟩ edge
  rintro _ ⟨p,_,_,rfl⟩
  exact p.nonneg

theorem darvas_le_smoothDistance (hf : b.DarvasPoint f) (hg : b.DarvasPoint g) :
    b.darvasDistance ν f g ≤ b.smoothDistance ν f g := by
  obtain ⟨p,start,finish,_⟩ := b.darvas_affine ν hf hg
  refine le_csInf ⟨p.length,p,start,finish,rfl⟩ ?_
  rintro _ ⟨q,h,k,rfl⟩
  exact (q.chain h k).distance_le

end Kahler.ComplexCover.Potential
