module

public import PCF.Flow.CoverModel
public import Kahler.Pluripotential.EnvelopeUnits

/-! # The two spatial obstacles in Lemma 6.4

Choose primitives of the two fixed background forms. The Monge–Ampère
measure is that of the actual envelope in reference volume units. Its
mass is determined before estimating it on the coincidence set.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow.CoverModel
open Kahler MeasureTheory Set
open Kahler.ComplexCover.Potential (branch)
open scoped ComplexOrder

variable {H X κ E F : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] [Nonempty X] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ν : Measure (Fin n → ℂ)} [haar : ν.IsAddHaarMeasure]
  {G : PCF.ParabolicTheory.Operator E F} (c : CoverModel H a ν G)

def obstacle (i : Bool) (h : H) (x : X) :=
  c.A * c.family.φ h x + branch i * c.model.P h x

def backgroundForm (i : Bool) := c.family.b.baseForm c.A (branch i)
def theta (i : Bool) := c.family.b.formVolume ν (c.backgroundForm i) univ

def form (i : Bool) (h : H) :=
  c.family.b.contactForm (c.family.u h) c.A (branch i) (c.model.P h)

/-- The raw volume of the form determines the scale in the external
unit-volume inequality. Contact fractions still use probability. -/
def envelopeMass := (c.family.b.inVolumeUnits ν (c.theta true)).real univ
def scale := volumeScale n c.envelopeMass
def scaledForm (j : κ) (y : Fin n → ℂ) := (c.scale : ℂ) • c.backgroundForm true j y

theorem obstacle_twice (i : Bool) (h : H) : a.Twice (c.obstacle i h) :=
  (c.family.represents h).contact_obstacle_twice _ _ (c.model.equation h).1

theorem form_eq (i : Bool) (h : H) {j : κ} {y : Fin n → ℂ} (hy : y ∈ (a.e j).source) :
    a.testForm (c.backgroundForm i) (c.obstacle i h) j y = c.form i h j y :=
  (c.family.represents h).contact_obstacle _ _ (c.model.equation h).1 hy

/-- Any choice of local primitives of the two signed forms suffices.
Only the two positive-slope solvers are needed. -/
structure Obstacles where
  background : Bool → a.Potential
  metric : ∀ i j y, y ∈ (a.e j).source → (background i).metric j y = c.backgroundForm i j y
  solve : ∀ i, (background i).AffineMA

namespace Obstacles
variable {c} (d : c.Obstacles)

def w (i : Bool) (h : H) := (d.background i).envelope (c.obstacle i h)

theorem psh (i : Bool) (h : H) : (d.background i).ContinuousPSH (d.w i h) :=
  ((d.solve i).envelope_greatest (a.continuous_test (c.obstacle_twice i h))).1.1

theorem envelope (i : Bool) (h : H) :
    a.IsUpperEnvelope (c.backgroundForm i) (c.obstacle i h) (d.w i h) :=
  (ComplexCover.Potential.envelope_iff_of_metric (d.metric i)).mpr
    ((d.solve i).envelope_greatest (a.continuous_test (c.obstacle_twice i h)))

def s (i : Bool) (h : H) := (sup_normalization (d.envelope i h).cont).choose
def z (i : Bool) (h : H) (x : X) := d.w i h x - d.s i h
def D (i : Bool) (h : H) := {x | d.w i h x = c.obstacle i h x}
def σ (i : Bool) (h : H) :=
  c.family.b.normalizedMA ν (d.background i).metric (d.w i h)
def energy (h : H) := ∫ x, -d.z true h x ∂c.family.b.inVolumeUnits ν (d.σ true h)

theorem cont (i : Bool) (h : H) : Continuous (d.z i h) :=
  (d.envelope i h).cont.sub continuous_const

theorem maximum (i : Bool) (h : H) : IsGreatest (range (d.z i h)) 0 :=
  (sup_normalization (d.envelope i h).cont).choose_spec

theorem below (i : Bool) (h : H) (x : X) : d.s i h + d.z i h x ≤ c.obstacle i h x := by
  rw [z, add_sub_cancel]
  exact (d.envelope i h).le x

theorem admissible (i : Bool) (h : H) : a.UpperTest (c.backgroundForm i) (d.z i h) :=
  (d.envelope i h).test.sub_const _

theorem measurable (i : Bool) (h : H) : MeasurableSet (d.D i h) :=
  measurableSet_eq_fun (d.envelope i h).cont.measurable
    (a.continuous_test (c.obstacle_twice i h)).measurable

/-- The obstacle itself is a local upper test at every point of D. -/
theorem positive (i : Bool) (h : H) (x : X) (hx : x ∈ d.D i h) :
    (c.form i h (a.index x) (a.point x)).PosSemidef := by
  rw [← c.form_eq i h (a.point_mem x)]
  exact (d.envelope i h).test.touch (c.obstacle_twice i h) (d.envelope i h).le x hx

theorem full (i : Bool) (h : H) : d.σ i h univ = c.theta i univ :=
  c.family.b.normalizedMA_mass ν (d.solve i) (d.metric i) (d.psh i h)

end Obstacles
end PCF.Flow.CoverModel
