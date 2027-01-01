module

public import PCF.LCMA.Surface
public import Kahler.SurfaceHolder

/-! # The fixed Sobolev embedding used on a complex curve

The flow supplies a first-order Sobolev inequality, already required
for the moving estimates. We use its background instance to bound the
Hölder seminorm, with the same norm as in the elliptic estimate.
-/
@[expose] public section
namespace PCF.LCMA
open Kahler MeasureTheory

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {a : ComplexCover ι κ X}

def SurfaceEmbedding (b : a.Potential) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure] : Prop :=
  ∃ S : ℝ, 0 < S ∧ ∀ v, a.Twice v → HolderBound (1/2) (S * b.sobolevW22 ν v) v

theorem SurfaceEmbedding.of_sobolev [CompactSpace X] [Nonempty X] {b : a.Potential}
    {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure] {w : a.Partition}
    (one : Fintype.card ι = 1) (lip : ∀ i, ChartBiLip (a.e i))
    (s : UniformMovingSobolev (Fintype.card ι) (b.energyFamily w ν)) :
    SurfaceEmbedding b ν := by
  obtain ⟨_,hc,fixed⟩ := b.origin_sobolev_two w ν one s
  exact b.holder_of_sobolev_two w ν one lip hc fixed

theorem SurfaceEmbedding.analysis [CompactSpace X] [Nonempty X] {b : a.Potential}
    {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure] (h : SurfaceEmbedding b ν)
    (w : a.Partition) : SurfaceAnalysis b (b.probability ν) := by
  obtain ⟨S,hs,embed⟩ := h
  obtain ⟨E,he,elliptic⟩ := b.sobolevW22_bound w ν
  exact ⟨b.sobolevW22 ν,E,S,he,hs,elliptic,embed⟩

end PCF.LCMA
