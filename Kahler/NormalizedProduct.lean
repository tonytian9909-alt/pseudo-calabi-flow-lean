module

public import Kahler.Pluripotential.NonPluripolar
public import Kahler.UnitTopPower
public import Kahler.RescalePotential
public import Kahler.MongeAmpere.AffineMAScale

/-! # Normalizing the background and the potential together

Changing the background by r multiplies each Monge–Ampère measure
by rⁿ. Here r is chosen from the top self-intersection. For a background
of chart mass one, the resulting non-pluripolar product therefore equals
the original chart measure, with no remaining scalar.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open Set MeasureTheory

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [MetricSpace M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  {a : ComplexCover ι κ M} {b : a.Potential}
  {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure] {u : M → ℝ}

section
variable [Nonempty M]

/-- Apply the normalization to the form, using its actual top power. -/
def unitWedge (b : a.Potential) : a.Potential := b.rescale b.unitScale_pos

theorem unitWedge_smooth (hb : b.Smooth) : b.unitWedge.Smooth :=
  b.rescale_smooth hb b.unitScale_pos

theorem unitWedge_probability (b : a.Potential) (ν : Measure (ι → ℂ))
    [ν.IsAddHaarMeasure] (hn : 0 < Fintype.card ι) :
    a.wedgeMeasure b.unitWedge.metric univ = b.probability ν := by
  obtain ⟨_,_,_,scale⟩ := a.exists_wedgeScale ν
  exact wedgeMeasure_normalized hn scale (b.rescale_metric b.unitScale_pos)

theorem unitWedge_volume (hn : 0 < Fintype.card ι) (unit : (b.volume ν).real univ = 1) :
    a.wedgeMeasure b.unitWedge.metric univ = b.volume ν := by
  rw [b.unitWedge_probability ν hn, probability, (ENNReal.toReal_eq_one_iff _).mp unit,
    inv_one, one_smul]

end

variable [Nonempty M]

theorem AffineMA.normalized_product (solve : b.AffineMA) (hb : b.Smooth)
    (hn : 0 < Fintype.card ι) (unit : (b.volume ν).real univ = 1)
    (hu : b.ContinuousPSH u) (s : ℝ) :
    b.unitWedge.IsNonPluripolar (fun x => b.unitScale * u x - s)
      (a.mongeAmpere ν b.metric u) := by
  obtain ⟨_,_,fin,scale⟩ := a.exists_wedgeScale ν
  have eq := b.rescale_metric b.unitScale_pos
  have h := solve.ma_limit ν (fun _ _ _ => rfl) hu
  have lim := (h.scale b.unitScale_pos eq).sub_const s
  have ref := solve.scale b.unitScale_pos eq
  have p := ref.nonPluripolar (unitWedge_smooth hb)
    (hu.scale_sub_const b.unitScale_pos eq s) fin scale.metric
  rw [lim.mongeAmpere_eq (fun _ _ _ => rfl), smul_smul, unitScale_cancel hn scale unit,
    one_smul] at p
  exact p

omit [Nonempty M] in
theorem AffineMA.ma_probability (solve : b.AffineMA)
    (unit : (b.volume ν).real univ = 1) (hu : b.ContinuousPSH u) :
    IsProbabilityMeasure (a.mongeAmpere ν b.metric u) :=
  ⟨(solve.ma_limit ν (fun _ _ _ => rfl) hu).mass.trans
    ((ENNReal.toReal_eq_one_iff _).mp unit)⟩

end Kahler.ComplexCover.Potential
