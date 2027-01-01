module

public import PCF.CkAlphaEstimate.SpeedRegularity
public import PCF.CkAlphaEstimate.CompactStates
public import PCF.Dissipation.DissContinuity
import Kahler.ChartPeak
public import PCF.Convergence.AtlasRate
public import PCF.Dissipation.CoverStationary
public import PCF.Dissipation.CoverContinuity
public import PCF.Convergence.LocalGeometry
public import PCF.Convergence.SmoothConvergence

/-! # The observables and topology of the properness argument

Define the scalar curvature by the Ricci identity, use the Dirichlet
integral of the same normalized velocity, and read the gradient from
the same family as in the weighted gradient estimates. The strong topology is induced
by the short-time coordinates. It is independent of the orbit metric.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow.CoverModel
open Kahler MeasureTheory Set PCF.ParabolicTheory.Higher PCF.Flow.ParabolicTheory

variable {H X κ E F Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] [Nonempty X] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ν : Measure (Fin n → ℂ)} [haar : ν.IsAddHaarMeasure]
  {P : PCF.ParabolicTheory.Poisson E Y} {ι : E →L[ℝ] F} {log : E → F}
  {c : CoverModel H a ν (P.evolution ι log)}
variable [CompleteSpace E] [CompleteSpace F]

/-- Interior estimates are measured on an actual cover by the inner
balls. The norms, including those of metric errors, are determined. -/
structure HigherData (r : c.Analysis) where
  ellipticity : H → ℝ
  geometry : ChartGeometry c.family r.norms ellipticity
  cover : ∀ x, ∃ i, ∃ z ∈ Metric.ball 0 1, a.e i z = x

namespace HigherData
variable {r : c.Analysis} (d : HigherData r)

include d in
theorem unitAtlas : a.UnitAtlas := d.geometry.unitAtlas d.cover

def errors : Errors H := atlasErrors d.unitAtlas c.smoothGeometry.smooth

theorem atlas : ChartNorms c.family r.norms (chartSize c.family) d.ellipticity :=
  d.geometry.norms d.unitAtlas c.smoothGeometry.background c.smoothGeometry.smooth

def obs : Observables H X :=
  c.charts.observables ν (haar := haar) (r.norms.grad r.norms.p) (chartSize c.family) d.ellipticity

theorem critical (h : H) : d.obs.diss h = 0 ↔ IsCscK c.model d.obs h :=
  c.charts.diss_zero_iff_scalar ν (haar := haar) c.mean c.centered r.poincare h

theorem stationary (l : H) (hl : IsCscK c.model d.obs l) : ∀ x, speed c.model l x = 0 :=
  (c.charts.speed_zero_iff_scalar ν (haar := haar) c.mean c.centered r.poincare l).mpr hl

theorem higher [CompleteSpace Y] :
    ContinuationEstimates.Higher c.model.criterionEquation r.criterion.norms d.obs.size d.obs.ellipticity :=
  ⟨r.higher_by_restart d.unitAtlas,
    (d.atlas.spectrum c.charts.pressure_one c.model.Rbar).determinant⟩

/-- Compactness only for families bounded in every order, with
continuous Dirichlet energy on the compact set. -/
def CompactFamilies (d : HigherData r) : Prop :=
  letI := TopologicalSpace.induced c.coord inferInstance
  ∀ U, U ⊆ regular c.model → UniformGeometry d.obs U →
    ∃ L, IsCompact L ∧ U ⊆ L ∧ ContinuousOn d.obs.diss L

theorem comparison : Comparison c.model d.obs d.errors := by
  constructor
  · intro k
    refine ⟨36 ^ ((k+2)*(k+2)),pow_nonneg (by norm_num) _,fun x _ y _ => ?_⟩
    have h := atlasErrors.interpolate d.unitAtlas c.smoothGeometry.smooth (k+2) x y
    rw [show 2 * (k+2) = 2*k+4 by omega] at h
    exact h
  · exact fun k => ⟨n,Nat.cast_nonneg _,fun x _ y _ =>
      atlasErrors.metric_control d.unitAtlas c.smoothGeometry.smooth k x y⟩

theorem eq_of_zero {k : ℕ} {u v : H} (h : d.errors.potential k u v = 0) : u = v := by
  apply c.faithful
  funext x
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm
    ((atlasErrors.point d.unitAtlas c.smoothGeometry.smooth k u v x).trans h.le) (abs_nonneg _)))

open scoped Matrix.Norms.Operator in
/-- Unpack the positive-time rate into simultaneous chart estimates.
No change of exponent or of the constants is needed. -/
theorem derivative_rate {φ : ℝ → H} {y : H} (rate : PositiveExponential d.errors φ y) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, 0 < s → ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, s ≤ t →
      ∀ i, ∀ x ∈ Metric.ball (0 : Fin n → ℂ) 1, ∀ j ≤ k+2, ∀ l ≤ k,
        ‖iteratedFDeriv ℝ j ((c.family.φ (φ t) - c.family.φ y) ∘ a.e i) x‖ +
        ‖iteratedFDeriv ℝ l ((c.family.u (φ t)).metric i - (c.family.u y).metric i) x‖ ≤
          C * Real.exp (-δ * t) := by
  obtain ⟨δ,hδ,decay⟩ := rate
  refine ⟨δ,hδ,fun s hs k => ?_⟩
  obtain ⟨C,hC,bound⟩ := decay s hs k
  exact ⟨C,hC,fun t ht i _ hx _ hj _ hl =>
    (atlasErrors.derivatives d.unitAtlas c.smoothGeometry.smooth k (φ t) y i hx hj hl).trans (bound t ht)⟩

open scoped ComplexOrder in
/-- The strong compact set is obtained from pointwise limits of the
potentials. Uniform geometry is only used on the original family. -/
theorem compact_families [CompleteSpace Y] : d.CompactFamilies := by
  intro U _ bound
  obtain ⟨D,hd⟩ := bound.2
  obtain ⟨R,range⟩ := d.geometry.range D
  have lower (h : H) (hh : h ∈ U) (i : κ) (x) (hx : x ∈ Metric.ball 0 1) :
      ((c.family.u h).metric i x - R.lo).PosSemidef :=
    (range h (hd h hh) i x (Metric.ball_subset_ball one_lt_two.le hx)).1
  exact r.geometry.compact_with d.unitAtlas bound.1 R.lo_pos lower d.obs.diss
    (fun {_ _ _ _} fam coord => r.continuous_diss d.unitAtlas fam coord)

theorem limits [CompleteSpace Y] :
    letI := TopologicalSpace.induced c.coord inferInstance
    Limits c.model d.obs d.errors := by
  let : TopologicalSpace H := TopologicalSpace.induced c.coord inferInstance
  have coord : Continuous c.coord := continuous_induced_dom
  refine ⟨?_,?_,atlasErrors.zeroth d.unitAtlas c.smoothGeometry.smooth⟩
  · intro U reg bound
    obtain ⟨L,compact,sub,diss⟩ := d.compact_families U reg bound
    refine ⟨L,compact,sub,diss,fun x => ?_,fun h _ => (d.critical h).mp⟩
    exact ((c.ev x).continuous.comp (ι.continuous.comp coord)).continuousOn.congr
      (fun h _ => (c.potential h x).symm)
  · intro U _ bound l _ k
    obtain ⟨B,hB⟩ := bound.1 k
    exact ⟨max 0 (B + chartSize c.family k l), le_max_left _ _, fun h hu =>
      (atlasErrors.triangle d.unitAtlas c.smoothGeometry.smooth k h l).trans
        ((add_le_add_left (hB h hu) _).trans (le_max_right _ _))⟩

variable [CompleteSpace Y]

/-- The moving mean vanishes in exactly the pressure gauge used to
define the Dirichlet dissipation. The chart peak estimate costs n
derivatives in complex dimension n, independent of the elapsed time. -/
theorem speed_from_density (tr : LCMA.TraceEstimate c.model.toFamily) :
    SpeedFromDensity c.model d.obs := by
  intro U hf τ ht
  obtain ⟨A,_,high⟩ := r.speed_regular d.unitAtlas tr U hf τ ht n
  obtain ⟨B,_,bound⟩ := hf
  obtain ⟨C,_,peak⟩ :=
    c.family.b.peak_dirichlet a.cutoffs ν d.unitAtlas c.dim r.poincare A B
  refine ⟨max 1 C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun h hh x => ?_⟩
  have hU : h ∈ U := by
    obtain ⟨φ,I,s,t,_,hw,_,into,rfl⟩ := hh
    exact into ⟨(le_add_of_nonneg_right ht.le).trans hw.1,hw.2⟩
  have h1 := high h hh
  have v := peak (c.family.represents h) (bound h hU) (c.charts.smoothSpeed h)
    (c.charts.speed_zero ν (haar := haar) c.mean c.centered h) h1.1 h1.2 x
  exact v.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
    ((c.family.u h).dirichlet_nonneg ν _))

/-- The same trace estimate controls both the solution and its velocity. -/
theorem traceEstimate (r : c.Analysis)
    (est : LCMA.CoverEstimates c.model.toFamily c.slice) : LCMA.TraceEstimate c.model.toFamily :=
  (LCMA.scaleResolvent_of_tested (c.family.b.probability ν)
    (c.tested r.poincare (r.geometry.spaces.resolvent r.geometry.unit est))).uniform.traceEstimate

/-- Use the identical LCMA and CT bounds at the reference and on the
original trajectory after recovering a bound for the density. -/
def strong {G W Z : Type*} [Group G] [MulAction G H]
    (est : LCMA.CoverEstimates c.model.toFamily c.slice)
    (fixed : c.model.OrbitDensity G)
    (action : letI := TopologicalSpace.induced c.coord inferInstance;
      ∀ g : G, Continuous (fun h : H => g • h))
    (eqv : Equivariance G c.model d.obs)
    (geo : letI := TopologicalSpace.induced c.coord inferInstance
      ∀ l, IsCscK c.model d.obs l →
        Nonempty (LocalGeometry G W Z c.model d.obs c.coord l)) :
    (∀ g : G, ∀ h, c.model.mabuchi (g • h) = c.model.mabuchi h) →
      StrongInputs G W Z c.model d.obs d.errors :=
  let tr := traceEstimate r est
  StrongInputs.of_geometry r.data.realization r.theory r.criterion.cauchy
    (from_density r.criterion tr d.higher) (d.speed_from_density tr) d.stationary
    c.continuous_ev fixed r.mabuchi_continuous action
    d.limits d.comparison eqv geo

end HigherData
end PCF.Flow.CoverModel
