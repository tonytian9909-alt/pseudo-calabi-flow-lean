module

public import Kahler.Sobolev.EntropySobolevReference
public import Kahler.Sobolev.EntropySobolevGain
public import Kahler.MovingEntropy
public import Kahler.CenteredSobolev
public import Kahler.TraceKernel
import Mathlib.Tactic.Positivity

/-! # Applying the entropy Sobolev inequality in one Kähler class

Normalize only the background. In this class the same volume identity
computes the moving entropy and the mixed intersection independently
of the moving metric's pointwise lower bound.
-/
@[expose] public section
noncomputable section
namespace Kahler
namespace ComplexCover.Potential
open MeasureTheory Set

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover ι κ X} {b : a.Potential}
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
  {u : a.Potential} {φ : X → ℝ}

include w ν in
theorem Represents.mixedIntegral_eq_inv (h : b.Represents u φ) (hn : 0 < Fintype.card ι) :
    b.mixedIntegral u b.unitScale = b.unitScale⁻¹ := by
  rw [b.mixedIntegral_unit u hn, ← b.probability_eq_riemannian ν, h.mean_trace w ν,
    div_self (by positivity), mul_one]

theorem energy_nashEntropy (b : a.Potential) (v : b.SameClass) (s : ℝ) :
    (b.energyFamily w ν v).nashEntropy s =
      ∫ x, |b.ratio v.val x| ^ s ∂v.val.riemannianProbability := by
  rw [MovingSlice.nashEntropy, b.energy_riemannian w ν v]
  rfl

/-- The metric and the coordinate measure disappear from the coefficient
except for the fixed intersection number. This equality is valid for
the actual energy convention of (1.1), with no loss of a factor two. -/
theorem nash_rhs (v : b.SameClass) (hn : 0 < Fintype.card ι) (C : ℝ) (f : X → ℝ) :
    C * b.mixedIntegral v.val b.unitScale *
      (∫ x, v.val.gradEnergy f x ∂v.val.riemannianProbability) =
      C * b.unitScale⁻¹ * (b.energyFamily w ν v).energy f := by
  obtain ⟨_,rep⟩ := v.property
  rw [rep.mixedIntegral_eq_inv w ν hn, MovingSlice.energy, b.energy_riemannian w ν v]
  simp_rw [← v.val.length_energy]
  rfl

/-- Transfer the literal mixed wedge and the complex gradient trace in
(1.1) to the normalized slice, including the change of background. -/
theorem nash_wedge_rhs (v : b.SameClass) (hn : 0 < Fintype.card ι) (C : ℝ) (f : X → ℝ) :
    C * b.unitWedge.mixedWedgeIntegral v.val *
      (∫ x, (v.val.chartNormSq f (a.index x) (a.point x)).re ∂v.val.riemannianProbability) =
      C * b.unitScale⁻¹ * (b.energyFamily w ν v).energy f := by
  rw [b.unitWedge.mixedWedgeIntegral_eq v.val hn, b.unitWedge_mixedIntegral]
  simp_rw [← v.val.gradEnergy_eq_trace f]
  exact nash_rhs w ν v hn C f

variable [ConnectedSpace X]

/-- For any prescribed entropy order and permitted gain, choose the
constant before the metric and the function. -/
theorem NashSobolevAt.moving {s χ : ℝ} (gs : b.unitWedge.NashSobolevAt s χ) (hb : b.Smooth)
    (hn : 2 ≤ Fintype.card ι) {p B : ℝ}
    (hs : (Fintype.card ι : ℝ) < s) (hχ : 1 < χ)
    (lt : χ < (Fintype.card ι : ℝ)*s / ((Fintype.card ι : ℝ)*s-s+Fintype.card ι))
    (hp : 1 < p) (hB : 0 < B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : b.SameClass, v.val.Smooth →
      (b.energyFamily w ν v).densityMoment p ≤ B → (b.energyFamily w ν v).CenteredSobolev χ C := by
  let := a.realAtlas
  have pos := (Nat.cast_nonneg (α := ℝ) (Fintype.card ι)).trans_lt hs
  obtain ⟨K,hK,entropy⟩ := MovingSlice.uniform_nashEntropy (ν := b.probability ν) hp pos hB
  have dim : 0 < Fintype.card ι := by omega
  obtain ⟨C,hC,apply⟩ := (b.unitWedge.nashSobolevAt_iff_integral (unitWedge_smooth hb)
    hn (b.unitWedge_mass dim) hs hχ lt).mp gs K hK
  have scale := b.unitScale_pos
  refine ⟨C*b.unitScale⁻¹, by positivity, fun v hv hm f hf => ?_⟩
  obtain ⟨ψ,rep⟩ := v.property
  have cap := entropy _ hm
  rw [b.energy_nashEntropy w ν] at cap
  have bound := apply v.val (Form.locallyKahler_metric hv).isKahler
    (by simpa only [rep.log_density_unit w ν dim] using cap)
    f (contMDiff_of_charts hf.1)
  rw [b.energy_riemannian w ν v]
  simp_rw [v.val.gradEnergy_eq_trace f] at bound
  exact bound.trans_eq (nash_wedge_rhs w ν v dim C f)

theorem NashSobolev.moving (gs : b.unitWedge.NashSobolev) (hb : b.Smooth)
    (hn : 2 ≤ Fintype.card ι) {s χ p B : ℝ}
    (hs : (Fintype.card ι : ℝ) < s) (hχ : 1 < χ)
    (lt : χ < (Fintype.card ι : ℝ)*s / ((Fintype.card ι : ℝ)*s-s+Fintype.card ι))
    (hp : 1 < p) (hB : 0 < B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : b.SameClass, v.val.Smooth →
      (b.energyFamily w ν v).densityMoment p ≤ B → (b.energyFamily w ν v).CenteredSobolev χ C :=
  (gs s χ).moving w ν hb hn hs hχ lt hp hB

end ComplexCover.Potential
end Kahler
