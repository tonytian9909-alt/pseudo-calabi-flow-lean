module

public import PCF.Equation.Charts.CoverChart
public import Kahler.HolderSpaces.LittleLogDensity
public import PCF.ShortTime.Spatial

/-! # The admissible set and logarithmic volume before solving for pressure

No pressure, action of translations or approximation by solutions is
used to construct the nonlinear second-order part of the equation.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow.CoverChart
open Kahler Set
open scoped ContDiff ComplexOrder

variable {H X κ E F : Type*} [MetricSpace X] [CompactSpace X] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ι : E →L[ℝ] F} (c : CoverChart H a ι)

def domain : Set E := c.family.b.positiveDomain ι c.lower

theorem open_domain : IsOpen c.domain := c.coordinates.open_positiveDomain c.family.b

theorem mem_domain (h : H) : c.coord h ∈ c.domain := by
  intro i y hy
  have e : (fun x => c.lower.ev x (ι (c.coord h))) = c.family.φ h := funext (c.potential h)
  rw [e, ComplexCover.hessian, (c.family.represents h).gram hy, add_sub_cancel]
  exact (c.family.u h).positive i y hy

def canonicalLog : E → F :=
  (c.coordinates.densityFamily c.family.b c.distance.chartBiLip).choose

theorem smooth_canonicalLog : ContDiffOn ℝ ∞ c.canonicalLog c.domain :=
  (c.coordinates.densityFamily c.family.b c.distance.chartBiLip).choose_spec.1

theorem canonicalLog_apply {u : E} (hu : u ∈ c.domain) (x : X) :
    c.ev x (c.canonicalLog u) = c.family.b.relativeDensity (fun y => c.ev y (ι u)) x :=
  (c.coordinates.densityFamily c.family.b c.distance.chartBiLip).choose_spec.2 u hu x

theorem canonicalLog_coord (h : H) (x : X) :
    c.ev x (c.canonicalLog (c.coord h)) = c.family.F h x := by
  rw [c.canonicalLog_apply (c.mem_domain h), funext (c.potential h),
    (c.family.represents h).relativeDensity_eq_ratio]
  rfl

/-- The only remaining field of the evolution operator is its pressure. -/
def withPressure (p : E → E) : PCF.ParabolicTheory.Operator E F :=
  ⟨ι,c.domain,c.canonicalLog,p⟩

end PCF.Flow.CoverChart
