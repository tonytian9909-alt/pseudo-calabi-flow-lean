module

public import PCF.Equation.Charts.CoordinateLaplacian
public import Kahler.LogDetDirection
public import Kahler.HolderSpaces.CoordinateCompletion
public import Kahler.WeightedFunctional
import Kahler.Heat.HeatLinearity

/-! # The unprojected operator on the whole open set of strong potentials

The logarithmic volume is smooth before any pressure problem is posed.
Its derivative acts on all strong directions. On a dense subset of the
domain it is the chart Laplacian of an ordinary cover potential.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow.CoverChart
open Kahler Set MatrixCalculus
open scoped ContDiff Topology ComplexOrder Matrix.Norms.Operator

variable {H X κ E F : Type*} [MetricSpace X] [CompactSpace X] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ι : E →L[ℝ] F} (c : CoverChart H a ι)

def scalar : F →L[ℝ] C(X,ℝ) := WeightedAverage.evaluate c.ev c.lower.continuous_ev
theorem scalar_apply (f : F) (x : X) : c.scalar f x = c.ev x f := rfl
def unit : E := c.coordinates.equiv.symm (c.coordinates.pieces.strongConst c.lower.β 1)

omit [CompactSpace X] in
theorem ev_unit (x : X) : c.ev x (ι c.unit) = 1 := by
  rw [ev, ← c.coordinates.ev, unit, c.coordinates.equiv.apply_symm_apply,
    c.coordinates.pieces.ev_strongConst]

theorem scalar_unit : c.scalar (ι c.unit) = 1 := ContinuousMap.ext c.ev_unit

def lap : E → E →L[ℝ] F := fderiv ℝ c.canonicalLog

theorem smooth_lap : ContDiffOn ℝ ∞ c.lap c.domain :=
  ((contDiffOn_infty_iff_fderiv_of_isOpen c.open_domain).mp c.smooth_canonicalLog).2

theorem log_chart {u : E} (hu : u ∈ c.domain) (s : Site a) :
    c.ev (a.e s.1 s.2) (c.canonicalLog u) = (Complex.log (c.metric s u).det).re -
      (Complex.log (c.family.b.metric s.1 s.2).det).re := by
  rw [c.canonicalLog_apply hu, c.metric_split]
  exact c.family.b.relativeDensity_eq (c.coordinates.regular u) hu s.2.property

theorem lap_chart {u : E} (hu : u ∈ c.domain) (s : Site a) (v : E) :
    c.ev (a.e s.1 s.2) (c.lap u v) =
      relativeReal (c.metric s u) (c.metricDirection s v) := by
  have slit : (c.metric s u).det ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (.inl (Complex.pos_iff.mp (((c.domain_iff u).mp hu s).det_pos)).1)
  have d := ((c.smooth_canonicalLog.contDiffAt
    (c.open_domain.mem_nhds hu)).differentiableAt (by simp)).hasFDerivAt
  exact log_derivative_apply d _ (c.hasFDerivAt_metric s u) slit
    (c.open_domain.eventually_mem hu |>.mono fun _ h => c.log_chart h s) v

theorem lap_represents {u : E} (hu : u ∈ c.domain) {g : a.Potential}
    (rep : c.family.b.Represents g (c.scalar (ι u))) (v : E) (y : X) :
    c.ev y (c.lap u v) = g.laplacian (c.scalar (ι v)) y := by
  let s : Site a := ⟨a.index y,a.point y,a.point_mem y⟩
  have h := c.lap_chart hu s v
  rw [c.metric_of_represents (u := u) rep,c.metricDirection_apply] at h
  simpa only [s,a.point_eq] using! h

theorem realized_coord (h : H) :
    c.family.b.Represents (c.family.u h) (c.scalar (ι (c.coord h))) := by
  rw [show ⇑(c.scalar (ι (c.coord h))) = c.family.φ h from funext (c.potential h)]
  exact c.family.represents h

def realized := {u | u ∈ c.domain ∧ ∃ g, c.family.b.Represents g (c.scalar (ι u))}

theorem dense_realized [CompleteSpace E] : c.domain ⊆ closure c.realized := by
  have hd := c.coordinates.strong_smooth_dense c.distance.chartBiLip
  intro u hu
  refine closure_mono ?_ (c.open_domain.inter_closure ⟨hu,hd u⟩)
  exact fun v h => ⟨h.1,c.represents_of_pos h.2 ((c.domain_iff v).mp h.1)⟩

theorem lap_unit [CompleteSpace E] {u : E} (hu : u ∈ c.domain) : c.lap u c.unit = 0 := by
  have ct : ContinuousOn (fun v => c.lap v c.unit) c.domain :=
    c.smooth_lap.continuousOn.clm_apply continuousOn_const
  apply ((ct _ hu).mono (show c.realized ⊆ c.domain from fun _ h => h.1)).eq_const_of_mem_closure
    (c.dense_realized hu)
  rintro w ⟨hw,g,rep⟩
  apply c.lower.sep
  intro x
  rw [map_zero]
  exact (c.lap_represents hw rep c.unit x).trans (by
    rw [c.scalar_unit]
    exact g.laplacian_const 1 x)

end PCF.Flow.CoverChart

