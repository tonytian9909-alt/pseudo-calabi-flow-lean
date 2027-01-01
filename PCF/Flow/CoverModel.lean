module

public import PCF.Equation.Poisson.CanonicalLog
public import Kahler.Pluripotential.ContactBackground
public import Kahler.RegularPath
public import PCF.Continuation.PotentialEstimate
public import PCF.Equation.Poisson.CoverPressure
public import PCF.C0Estimate.CoverMoment
public import PCF.ShortTime.UniformLocalTheory
public import PCF.ShortTime.Normalization
public import LCMA.Cover
import Mathlib.Tactic.Abel

/-! # One geometric realization for all three analytic branches

The pressure used below is computed from the spatial operator that
generates the short-time flow. Its moving mean is computed with the
volume on the very same cover used for the LCMA resolvent tests.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow
open Kahler MeasureTheory Set Filter Function
open scoped Topology ContDiff

variable {H X κ E F : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] [Nonempty X] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ν : Measure (Fin n → ℂ)} [ν.IsAddHaarMeasure]
  {G : PCF.ParabolicTheory.Operator E F}

structure CoverFields (H : Type*) (a : ComplexCover (Fin n) κ X)
    (G : PCF.ParabolicTheory.Operator E F) extends CoverChart H a G.ι where
  domain_eq : G.U = toCoverChart.domain
  log_eq : EqOn G.H toCoverChart.canonicalLog G.U

section Fields
omit [Nonempty X] [MeasurableSpace X] [BorelSpace X]

/-- This constructor supplies both identifications by definition. The pressure
already takes values in the strong space. -/
def CoverChart.fields {ι : E →L[ℝ] F} (d : CoverChart H a ι) (p : E → E) :
    CoverFields H a (d.withPressure p) :=
  ⟨d, rfl, fun _ _ => rfl⟩

theorem CoverFields.adm (f : CoverFields H a G) (h : H) : f.coord h ∈ G.U :=
  f.domain_eq.symm ▸ f.mem_domain h

theorem CoverFields.density (f : CoverFields H a G) (h : H) (x : X) :
    f.ev x (G.H (f.coord h)) = f.family.F h x := by
  rw [f.log_eq (f.adm h)]
  exact f.canonicalLog_coord h x

theorem CoverFields.smoothLog (f : CoverFields H a G) : ContDiffOn ℝ ∞ G.H G.U :=
  (f.smooth_canonicalLog.mono f.domain_eq.subset).congr f.log_eq

end Fields

omit [Nonempty X] [MeasurableSpace X] [BorelSpace X] in
theorem CoverFields.injective (f : CoverFields H a G) : Injective G.ι :=
  f.coordinates.injective

omit [Nonempty X] [MeasurableSpace X] [BorelSpace X] in
theorem CoverFields.regular (f : CoverFields H a G) (v : E) :
    a.Twice (fun x => f.ev x (G.ι v)) :=
  f.coordinates.regular v

/-- Add the pointwise Poisson equation after checking the projected
source in the raw coordinate spaces. -/
structure CoverModel (H : Type*) (a : ComplexCover (Fin n) κ X)
    (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure] (G : PCF.ParabolicTheory.Operator E F)
    extends CoverFields H a G where
  smoothGeometry : toCoverChart.SmoothGeometry
  poisson : ∀ h x, (family.u h).laplacian (fun y => lower.ev y (G.ι (G.P (toCoverChart.coord h)))) x =
    (family.frame h x).traceRicci - family.b.meanScalar ν

namespace CoverModel
variable (c : CoverModel H a ν G)

omit [Nonempty X] in
theorem sep : ∀ y z, (∀ x, c.ev x y = c.ev x z) → y = z := c.lower.sep

omit [Nonempty X] in
theorem continuous_ev : Continuous c.ev := c.lower.continuous_ev

/-- The strong coordinate is continuous up to the endpoints. The weaker
coordinate is differentiable there, and the scalar potential is jointly
C⁴ on the time interior in every chart. -/
def smooth : (ℝ → H) → Set ℝ → Prop :=
  RegularPath c.coord G.ι (fun i h z => c.family.φ h (a.e i z)) (fun i => (a.e i).source) 4

omit [Nonempty X] in
theorem joint (φ : ℝ → H) (I : Set ℝ) (s : c.smooth φ I) (i : κ) :
    ContDiffOn ℝ 4 (fun z : ℝ × (Fin n → ℂ) => (c.family.u (φ z.1)).v i z.2)
      (interior I ×ˢ (a.e i).source) := by
  refine ((s.2.2 i).add ((c.family.b.smooth i).comp contDiffOn_snd (fun _ hz => hz.2))).congr ?_
  intro z hz
  exact sub_eq_iff_eq_add.mp (c.family.represents (φ z.1) i z.2 hz.2)

omit [Nonempty X] in
theorem smooth_local (φ : ℝ → H) (I : Set ℝ)
    (h : ∀ t ∈ I, ∃ ψ J, c.smooth ψ J ∧ J ∈ 𝓝[I] t ∧ EqOn φ ψ J) :
    c.smooth φ I :=
  RegularPath.locality h

omit [Nonempty X] in
theorem translate (φ : ℝ → H) (s T b : ℝ) (h : c.smooth φ (Ico s T)) :
    c.smooth (fun t => φ (t + b)) (Ico (s - b) (T - b)) :=
  RegularPath.translate h b

/-- Fix both signs before using any member of the potential family. -/
def A := c.family.b.contactA (c.family.b.meanScalar ν)

omit [Nonempty X] in
theorem size : c.family.b.ContactSize c.A (c.family.b.meanScalar ν) c.family.b.contactL :=
  c.family.b.contactSize _

omit [Nonempty X] in
theorem positive : 0 < c.A := c.size.nonneg.trans_lt c.size.lt

def Q (h : H) (x : X) := c.ev x (G.ι (G.P (c.coord h)))

omit [Nonempty X] in
theorem twice (h : H) : a.Twice (c.Q h) := c.regular (G.P (c.coord h))

def model : Model H X where
  toPressure := c.family.pressureOfOppositeSign ν c.dim c.Q (c.family.b.meanScalar ν) c.twice c.poisson
  potential := c.family.φ
  smooth := c.smooth
  mabuchi h := c.family.b.mabuchi ν (c.family.u h) (c.family.φ h)
  A := c.A
  positive := c.positive

theorem mean (f : X → ℝ) : c.model.mean f = ∫ x, f x ∂c.family.b.probability ν := rfl

theorem centered (h : H) :
    c.model.moving h (c.model.P h) = 0 :=
  (c.family.movingIntegral ν h (c.model.P h)).symm.trans
    (c.family.centerMoving_zero ν (fun s x => -c.Q s x) h)

theorem pressure_eq (h : H) (x : X) :
    c.model.P h x = (∫ y, c.Q h y ∂(c.family.u h).probability ν) - c.Q h x :=
  c.family.pressureOfOppositeSign_eq ν c.dim c.Q (c.family.b.meanScalar ν) c.twice c.poisson h x

def charts : c.model.InCharts a where
  b := c.family.b
  u := c.family.u
  represents := c.family.represents
  density := fun _ => rfl
  ricci := fun _ _ => rfl
  density_c3 h i := (c.smoothGeometry.density h i).of_le (by simp)
  pressure h i := (c.twice h i).neg.sub contDiffOn_const
  poisson _ _ h := h.2
  joint := c.joint

theorem trace : c.charts.Trace := by
  intro h x
  have e : (c.family.frame h x).T 0 = (Wedge.trace (c.family.frame h x).w : ℂ) :=
    (c.family.frame h x).value
  exact (congrArg Complex.re e).symm

def slice (h : H) : c.family.b.SameClass := (c.family.represents h).member

theorem tested (hp : UniformMovingPoincare (c.family.b.energyFamily a.cutoffs ν))
    (h : LCMA.CoverResolvent c.model.toFamily c.slice) :
    LCMA.ResolventFamily c.model.toFamily (LCMA.Tested (c.family.b.probability ν)) :=
  h.tested a.cutoffs ν hp (fun _ => rfl) c.mean (fun _ _ _ eq => eq)

/-- The first variation acts on the lower norm. Regularity and
reconstruction are only needed for strong paths starting in the model. -/
structure SliceData extends ParabolicTheory.EnergySlice G c.coord c.smooth where
  integral : ∀ h f, mean (c.coord h) f =
    ∫ x, c.ev x f ∂(c.family.u h).probability ν

variable {c} (d : c.SliceData)

include d in
theorem SliceData.pressure_mean (h : H) :
    (∫ x, c.Q h x ∂(c.family.u h).probability ν) = c.model.entropy h := by
  change (∫ x, c.ev x (G.ι (G.P (c.coord h))) ∂(c.family.u h).probability ν) = _
  rw [← d.integral,d.gauge _ (c.adm h),d.integral]
  simp_rw [c.density]
  exact c.family.movingIntegral ν h (c.family.F h)

def SliceData.realization : ParabolicTheory.Realization c.model G where
  coord := c.coord
  adm := c.adm
  data := d.toEnergySlice
  ev := c.ev
  sep := c.sep
  potential := c.potential
  log := c.density
  pressure h x := by
    rw [c.pressure_eq, d.pressure_mean, sub_sub_cancel]
    rfl

omit [Nonempty X] in
include d in
theorem SliceData.joint (f : E → F) (hf : ContinuousOn f G.U)
    (φ : ℝ → H) (I : Set ℝ) (s : c.smooth φ I) :
    ContinuousOn (fun z : ℝ × X => c.ev z.2 (f (c.coord (φ z.1)))) (I ×ˢ univ) := by
  have u := (d.toStrong φ I s).1
  have obs := hf.comp u (fun t _ => c.adm (φ t))
  have m : MapsTo (Prod.fst : ℝ × X → ℝ) (I ×ˢ univ) I := fun _ h => h.1
  exact (c.continuous_ev.comp continuous_snd).continuousOn.clm_apply (obs.comp continuousOn_fst m)

include d in
theorem SliceData.endpoints (th : G.Theory) : c.charts.ThroughBoundary where
  potential φ I hs := (d.joint G.ι G.ι.continuous.continuousOn φ I hs).congr
    (fun _ _ => (c.potential _ _).symm)
  density φ I hs := (d.joint G.H th.log.continuousOn φ I hs).congr
    (fun _ _ => (c.density _ _).symm)

end CoverModel
end PCF.Flow
