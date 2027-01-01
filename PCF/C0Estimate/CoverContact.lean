module

public import PCF.C0Estimate.CoverObstacle
public import PCF.Dissipation.CoverEnergyVariation
public import Kahler.Pluripotential.ContactDensity
public import Kahler.Pluripotential.ContactFinite
public import Kahler.Pluripotential.ContactIntegral
public import Kahler.Pluripotential.ContactMeasure
import Mathlib.Tactic.Linarith

/-! # Geometry of the two coincidence sets in Lemma 6.4

The determinant is bounded on the whole semipositive locus of the
obstacle. Weighted penalties give domination on the coincidence set
with the same constant. No contact restriction equality is needed.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow.CoverModel
open Kahler MeasureTheory Set
open Kahler.ComplexCover.Potential (branch)

variable {H X κ E F : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] [Nonempty X] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ν : Measure (Fin n → ℂ)} [haar : ν.IsAddHaarMeasure]
  {G : PCF.ParabolicTheory.Operator E F} (c : CoverModel H a ν G)

def cap (i : Bool) := (c.A + branch i * c.model.Rbar / n)^n

theorem cap_pos (i : Bool) : 0 < c.cap i := by
  have p := c.size.pos i
  rw [Fintype.card_fin] at p
  exact pow_pos p _

omit [Nonempty X] in
theorem theta_lower (i : Bool) :
    ENNReal.ofReal ((c.A - c.family.b.contactL)^n) • c.family.b.probability ν ≤ c.theta i := by
  rw [theta, ComplexCover.Potential.formVolume, Measure.restrict_univ]
  apply Contact.le_withDensity
  intro x
  simpa only [Fintype.card_fin, backgroundForm] using c.size.det_lower i x

instance theta_finite (i : Bool) : IsFiniteMeasure (c.theta i) :=
  c.size.finite ν i

namespace Obstacles
variable {c} (d : c.Obstacles)

theorem nonpos (i : Bool) (h : H) (x : X) : d.z i h x ≤ 0 :=
  (d.maximum i h).2 (mem_range_self x)

theorem dominated (i : Bool) (h : H) :
    d.σ i h ≤ ENNReal.ofReal (c.cap i) • ((c.family.u h).probability ν).restrict (d.D i h) := by
  refine c.family.b.normalized_envelope_le ν (d.solve i) (c.obstacle_twice i h)
    (c.cap_pos i) ((c.family.represents h).mass_real a.cutoffs ν) ?_
  intro x pos
  have eq : a.testForm (d.background i).metric (c.obstacle i h) (a.index x) (a.point x) =
      c.form i h (a.index x) (a.point x) := by
    rw [← c.form_eq i h (a.point_mem x), ComplexCover.testForm, ComplexCover.testForm,
      d.metric i _ _ (a.point_mem x)]
  unfold ComplexCover.Potential.detRatio
  rw [eq] at pos ⊢
  have dim : 0 < Fintype.card (Fin n) := by rw [Fintype.card_fin]; exact c.dim
  have p := c.family.b.contact_det (c.family.u h) c.A (branch i)
    (P := c.model.P h) (R := c.model.Rbar) dim (c.model.equation h).1
    (fun y => congrFun (c.model.equation h).2 y) x pos
  rw [Fintype.card_fin] at p
  exact p

instance finite (i : Bool) (h : H) : IsFiniteMeasure (d.σ i h) :=
  ⟨((d.dominated i h) univ).trans_lt (by
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))⟩

theorem mass (i : Bool) (h : H) :
    3 / 4 ≤ ((c.family.u h).probability ν).real (d.D i h) := by
  have f := c.size.fraction i
  rw [Fintype.card_fin] at f
  have l := Contact.mass_ge (c.theta_lower i) (pow_pos (sub_pos.mpr c.size.lt) _)
  have e : (c.theta i).real univ = (d.σ i h).real univ :=
    congrArg ENNReal.toReal (d.full i h).symm
  exact le_of_mul_le_mul_right (f.trans ((l.trans_eq e).trans
    ((Contact.mass_le (c.cap_pos i).le (d.dominated i h)).trans_eq (mul_comm _ _))))
      (c.cap_pos i)

theorem intersection (h : H) :
    1/2 ≤ ((c.family.u h).probability ν).real (d.D true h ∩ d.D false h) :=
  Contact.inter_mass _ (d.measurable _ h) (d.measurable _ h) (d.mass _ h) (d.mass _ h)

theorem contact (h : H) (x : X) (hx : x ∈ d.D true h ∩ d.D false h) :
    2 * c.A * c.family.φ h x ≤ d.s true h + d.s false h := by
  have e : d.w true h x = c.A * c.family.φ h x + c.model.P h x := by
    simpa only [obstacle, branch, ite_true, one_mul] using
      (show d.w true h x = c.obstacle true h x from hx.1)
  have f : d.w false h x = c.A * c.family.φ h x - c.model.P h x := by
    simpa [obstacle, branch, sub_eq_add_neg] using
      (show d.w false h x = c.obstacle false h x from hx.2)
  have ht := sub_nonpos.mp (show d.w true h x - d.s true h ≤ 0 from d.nonpos true h x)
  have hf := sub_nonpos.mp (show d.w false h x - d.s false h ≤ 0 from d.nonpos false h x)
  linarith only [e, f, ht, hf]

theorem energy_le (h : H) :
    d.energy h ≤ c.family.b.referenceMass ν * c.cap true * c.model.moving h (fun x => -d.z true h x) := by
  rw [energy, c.family.b.integral_inVolumeUnits, mul_assoc,
    c.charts.moving_eq ν (haar := haar) c.mean]
  apply mul_le_mul_of_nonneg_left _ (c.family.b.referenceMass_pos ν).le
  exact Contact.integral_le (c.cap_pos true).le (d.dominated true h)
    (fun x => neg_nonneg.mpr (d.nonpos _ _ x))
    ((d.cont true h).neg.integrable_of_hasCompactSupport
      (μ := (c.family.u h).probability ν) (HasCompactSupport.of_compactSpace _))

/-- The two numbers in the abstract pressure estimate are now the
actual mass of D and integral over D, for D the coincidence intersection. -/
def pair {b : ℝ} (normal : c.charts.Normalized ν (haar := haar))
    (alpha : AlphaInvariant c.model.mean c.family.b.admissible)
    (bound : c.charts.momentConstant ν (haar := haar) c.mean alpha ≤ b) :
    EnvelopePair c.model b where
  z := d.z
  s := d.s
  cont := d.cont
  plus h x := by
    simpa only [obstacle, branch, ite_true, one_mul] using! d.below true h x
  minus h x := by
    simpa [obstacle, branch, sub_eq_add_neg] using! d.below false h x
  energy := d.energy
  domination := ⟨_, mul_nonneg (c.family.b.referenceMass_pos ν).le (c.cap_pos true).le,
    d.energy_le⟩
  contact h := by
    let μ := (c.family.u h).probability ν
    let D := d.D true h ∩ d.D false h
    have jb := add_nonneg (c.charts.jNonneg ν (haar := haar) c.mean normal h)
      ((c.charts.momentConstant_pos ν (haar := haar) c.mean alpha).le.trans bound)
    have sup (x) : c.family.φ h x ≤ c.model.mean (c.model.potential h) + b :=
      (c.charts.supPotential_le ν (haar := haar) c.mean alpha h x).trans
        (add_le_add le_rfl bound)
    have ip : Integrable (c.family.φ h) μ :=
      (c.charts.contPotential h).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    refine ⟨μ.real D, ∫ x in D, c.family.φ h x ∂μ, d.intersection h, ?_⟩
    rw [c.charts.gap_eq ν (haar := haar) c.mean h]
    exact Contact.contact_integral μ ((d.measurable true h).inter (d.measurable false h))
      ip jb sup (d.contact h)

end Obstacles
end PCF.Flow.CoverModel
