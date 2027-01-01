module

public import Kahler.TopWedgeScale
public import Kahler.IntersectionVolume
public import Kahler.MongeAmpere.MongeAmpereScale
import Kahler.CoverShift
import Mathlib.Topology.Algebra.IsUniformGroup.Basic

/-! # Unit top self-intersection versus unit chart volume

If the chart volume has mass one, the top self-intersection is exactly
the common factor c. Scaling the form by its inverse n-th root cancels
c for the background and for every uniformly approximable potential.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover
open MeasureTheory Set Filter
open scoped ENNReal ComplexOrder

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [MetricSpace M]
  [MeasurableSpace M] [BorelSpace M] {a : ComplexCover ι κ M} {b k : a.Potential}
  {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure] {c : ℝ≥0∞} {μ : Measure M}
  {u : M → ℝ}

theorem Potential.IsMALimit.sub_const (h : b.IsMALimit ν u μ) (s : ℝ) :
    b.IsMALimit ν (fun x => u x - s) μ := by
  obtain ⟨v,φ,rep,lim,weak⟩ := h.witness
  refine ⟨h.finite,fun n => (v n).shift s,fun n x => φ n x - s,
    fun n => (rep n).shift s,?_,fun g => ?_⟩
  · have fixed : TendstoUniformly (fun _ : ℕ => fun _ : M => s) (fun _ => s) atTop :=
      Metric.tendstoUniformly_iff.mpr fun _ he =>
        Eventually.of_forall fun _ _ => by simpa using he
    exact lim.sub fixed
  · simp only [Potential.shift_volume]
    exact weak g

namespace Potential

variable [CompactSpace M] [Nonempty M]

/-- The measure used in intersection numbers is the exterior power
computed with the complex orientation on the finite cover. -/
theorem wedgeMeasure_eq_topPower (b : a.Potential) :
    a.wedgeMeasure b.metric univ = b.topPower := by
  rw [b.wedgeMeasure_eq b.metric MeasurableSet.univ
      (fun i y hy _ => (b.positive i y hy).posSemidef),
    ← b.volume_eq_inVolumeUnits_formVolume MeasureTheory.volume b (fun _ _ _ => rfl),
    topPower, b.riemannianVolume_eq, smul_smul, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow zero_le_two]
  norm_num

theorem topMass_of_wedgeScale (scale : a.WedgeScale ν c) (b : a.Potential) :
    b.topMass = c.toReal * (b.volume ν).real univ := by
  rw [topMass, ← b.wedgeMeasure_eq_topPower, scale.metric, measureReal_ennreal_smul_apply]

/-- The product of the change of units and the metric homothety is
exactly the normalization of the original measure. -/
theorem unitScale_factor (b : a.Potential) (hn : 0 < Fintype.card ι)
    (scale : a.WedgeScale ν c) :
    c * ENNReal.ofReal (b.unitScale ^ Fintype.card ι) = (b.volume ν univ)⁻¹ := by
  have unit : c * ENNReal.ofReal (b.unitScale ^ Fintype.card ι) * b.volume ν univ = 1 := by
    apply (ENNReal.toReal_eq_one_iff _).mp
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal
      (pow_nonneg b.unitScale_pos.le _), mul_comm c.toReal, mul_assoc,
      ← measureReal_def, ← topMass_of_wedgeScale scale]
    exact b.unitScale_mass hn
  let := b.volume_finite ν
  let := b.volume_open_pos ν
  rw [← one_mul (b.volume ν univ)⁻¹, ← unit, mul_assoc,
    ENNReal.mul_inv_cancel (isOpen_univ.measure_ne_zero _ univ_nonempty)
      (measure_ne_top _ _), mul_one]

theorem unitScale_cancel (hn : 0 < Fintype.card ι) (scale : a.WedgeScale ν c)
    (unit : (b.volume ν).real univ = 1) :
    c * ENNReal.ofReal (b.unitScale ^ Fintype.card ι) = 1 := by
  rw [b.unitScale_factor hn scale, (ENNReal.toReal_eq_one_iff _).mp unit, inv_one]

theorem wedgeMeasure_normalized (hn : 0 < Fintype.card ι) (scale : a.WedgeScale ν c)
    (eq : ∀ i y, y ∈ (a.e i).source → k.metric i y = (b.unitScale : ℂ) • b.metric i y) :
    a.wedgeMeasure k.metric univ = b.probability ν := by
  rw [scale.metric, b.volume_eq_scaled_formVolume ν k b.unitScale_pos.le eq,
    ← b.volume_eq_inVolumeUnits_formVolume ν b (fun _ _ _ => rfl),
    smul_smul, b.unitScale_factor hn scale]
  rfl

end Potential
end Kahler.ComplexCover
