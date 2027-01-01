module

public import Kahler.UnitIntersection
public import Kahler.Pluripotential.ContactUnits

/-! # Unit top power is independent of preliminary positive rescaling

The top mass uses the complex orientation. A preliminary homothety
disappears after normalization. For the contact backgrounds this
holds for the actual local primitives.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MeasureTheory Set

section
variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X]
  {a : ComplexCover ι κ X} {b k : a.Potential} {A R L c : ℝ}

theorem eq_of_primitives (h : ∀ i y, b.v i y = k.v i y) : b = k := by
  have e : b.v = k.v := funext fun i => funext (h i)
  cases b
  cases k
  cases e
  rfl

theorem ContactSize.scaledBasePotential_eq (h : b.ContactSize A R L) (hb : b.Smooth) (i : Bool) (hc : 0 < c) :
    h.scaledBasePotential hb i hc = (h.basePotential hb i).rescale hc :=
  eq_of_primitives (b.scaledBasePrimitive_eq A (branch i) c)

end

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover ι κ X} {b k : a.Potential} {c : ℝ}

theorem topMass_of_scaled_metric (hc : 0 < c)
    (eq : ∀ i y, y ∈ (a.e i).source → k.metric i y = (c : ℂ) • b.metric i y) :
    k.topMass = c ^ Fintype.card ι * b.topMass := by
  rw [topMass, b.topPower_of_scaled_metric hc eq, measureReal_ennreal_smul_apply,
    ENNReal.toReal_ofReal (pow_nonneg hc.le _), topMass]

theorem unitScale_mul_of_scaled_metric (hn : 0 < Fintype.card ι) (hc : 0 < c)
    (eq : ∀ i y, y ∈ (a.e i).source → k.metric i y = (c : ℂ) • b.metric i y) :
    k.unitScale * c = b.unitScale := by
  apply (pow_left_inj₀ (mul_pos k.unitScale_pos hc).le b.unitScale_pos.le hn.ne').mp
  apply mul_right_cancel₀ b.topMass_pos.ne'
  rw [mul_pow, mul_assoc, ← topMass_of_scaled_metric hc eq, k.unitScale_mass hn,
    b.unitScale_mass hn]

theorem unitWedge_rescale (b : a.Potential) (hn : 0 < Fintype.card ι) (hc : 0 < c) :
    (b.rescale hc).unitWedge = b.unitWedge := by
  apply eq_of_primitives
  intro i y
  change (b.rescale hc).unitScale * (c * b.v i y) = b.unitScale * b.v i y
  rw [← mul_assoc, unitScale_mul_of_scaled_metric hn hc (b.rescale_metric hc)]

namespace ContactSize
variable {A R L : ℝ} (h : b.ContactSize A R L)

theorem unitWedge_scaledBasePotential (hb : b.Smooth) (i : Bool) (hn : 0 < Fintype.card ι)
    (hc : 0 < c) :
    (h.scaledBasePotential hb i hc).unitWedge = (h.basePotential hb i).unitWedge := by
  rw [h.scaledBasePotential_eq hb i hc, unitWedge_rescale _ hn]

end ContactSize
end Kahler.ComplexCover.Potential
