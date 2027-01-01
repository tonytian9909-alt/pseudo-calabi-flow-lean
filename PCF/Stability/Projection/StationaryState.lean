module

public import PCF.Flow.NormalizedProblem

/-! # Stationary states in the normalized chart

The mean scalar curvature is fixed by the Kähler class. At the zero
potential the chosen local representative gives the background metric,
so the reference state has zero strong coordinate.
-/
@[expose] public section
namespace PCF.Flow
open Kahler MeasureTheory

variable {X κ : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [Fintype κ] {n : ℕ} {a : ComplexCover (Fin n) κ X}

namespace CoverModel.HigherData

variable [CompactSpace X] [Nonempty X] {H E F Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {ν : Measure (Fin n → ℂ)} [ν.IsAddHaarMeasure]
  {P : PCF.ParabolicTheory.Poisson E Y} {ι : E →L[ℝ] F} {log : E → F}
  {c : CoverModel H a ν (P.evolution ι log)} {r : c.Analysis}

/-- The converse of `HigherData.constantScalar` uses the mean of the
moving scalar curvature with respect to its own probability volume. -/
theorem isCscK (d : HigherData r) {l : H} (hl : (c.family.u l).ConstantScalar) :
    IsCscK c.model d.obs l := by
  obtain ⟨k,hk⟩ := hl
  have mean : (c.family.u l).meanScalar ν = k := by
    simp [ComplexCover.Potential.meanScalar, hk, integral_const, probReal_univ]
  intro x
  exact (c.charts.scalar_intrinsic l x).trans ((hk x).trans
    (mean.symm.trans ((c.family.represents l).meanScalar_eq a.cutoffs ν c.background)))

end CoverModel.HigherData

omit [MeasurableSpace X] [BorelSpace X] in
theorem CoverChart.coord_eq_zero [CompactSpace X] {H E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ι : E →L[ℝ] F} (c : CoverChart H a ι) {h : H} (hz : c.family.φ h = 0) :
    c.coord h = 0 := by
  apply c.coordinates.injective
  rw [map_zero]
  apply c.lower.sep
  intro x
  change c.ev x (ι (c.coord h)) = c.ev x 0
  rw [c.potential, hz, map_zero]
  rfl

namespace NormalizedChart

variable (b : a.Potential) (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]

theorem origin_constantScalar (hl : b.ConstantScalar) :
    ((family b ν).u (origin b ν)).ConstantScalar := by
  obtain ⟨k,hk⟩ := hl
  have rep : b.Represents ((family b ν).u (origin b ν)) 0 :=
    (family b ν).represents (origin b ν)
  exact ⟨k, fun x => (rep.scalar_eq_of_zero x).trans (hk x)⟩

theorem coord_origin [CompactSpace X] [Nonempty X] (hd : b.BackgroundDistance)
    (hb : b.Smooth) (hn : 0 < n) {β : ℝ} (pos : 0 < β) (lt : β < 1) :
    (chart b ν hd hb hn pos lt).coord (origin b ν) = 0 :=
  (chart b ν hd hb hn pos lt).coord_eq_zero (h := origin b ν) rfl

end NormalizedChart
end PCF.Flow
