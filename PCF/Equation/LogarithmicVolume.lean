module

public import PCF.Equation.Poisson.CanonicalLaplacian
public import PCF.Equation.InitialGauge

/-! # Identifying the frozen operator on the full open cone

Differentiate the canonical log determinant on the entire admissible
set, before any pressure estimates or approximation by solutions.
At smooth states it agrees with the projected solver.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow.CoverModel
open Kahler MeasureTheory Set MatrixCalculus
open scoped Topology ComplexOrder Matrix.Norms.Operator

variable {H X κ E F Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ν : Measure (Fin n → ℂ)} [haar : ν.IsAddHaarMeasure]
  {P : PCF.ParabolicTheory.Poisson E Y} {ι : E →L[ℝ] F} {log : E → F}
  {c : CoverModel H a ν (P.evolution ι log)}

/-- The pointwise equation is independent of the log density and the
particular realization of the projected target. -/
def IsLaplacian (c : CoverModel H a ν (P.evolution ι log)) (u : E) (D : E →L[ℝ] F) : Prop :=
  ∀ x : Site a, ∀ v, c.ev (a.e x.1 x.2) (D v) =
    relativeReal (c.metric x u) (c.metricDirection x v)

theorem IsLaplacian.unique {u : E} {A B : E →L[ℝ] F}
    (h : c.IsLaplacian u A) (k : c.IsLaplacian u B) : A = B := by
  apply ContinuousLinearMap.ext
  intro v
  apply c.sep
  intro y
  let x : Site a := ⟨a.index y,a.point y,a.point_mem y⟩
  simpa only [x,a.point_eq] using (h x v).trans (k x v).symm

section
variable (c) {u : E}

theorem density_chart (hu : u ∈ P.U) (x : Site a) :
    c.ev (a.e x.1 x.2) (log u) = (Complex.log (c.metric x u).det).re -
      (Complex.log (c.family.b.metric x.1 x.2).det).re := by
  rw [show log u = c.canonicalLog u from c.log_eq hu]
  exact c.log_chart (c.domain_eq.subset hu) x

/-- The principal operator is the real part of the complex trace,
with no extra factor from the real Laplace–Beltrami convention. -/
theorem linearization_chart (hu : u ∈ P.U) (x : Site a) (v : E) :
    c.ev (a.e x.1 x.2) (fderiv ℝ log u v) =
      relativeReal (c.metric x u) (c.metricDirection x v) := by
  have e : log =ᶠ[𝓝 u] c.canonicalLog := (P.op.eventually_mem hu).mono fun _ h => c.log_eq h
  rw [e.fderiv_eq]
  exact c.lap_chart (c.domain_eq.subset hu) x v

theorem isLaplacian (hu : u ∈ P.U) : c.IsLaplacian u (fderiv ℝ log u) :=
  c.linearization_chart hu

theorem linearization_coord (h : H) (v : E) (y : X) :
    c.ev y (fderiv ℝ log (c.coord h) v) =
      (c.family.u h).laplacian (fun z => c.ev z (ι v)) y := by
  let x : Site a := ⟨a.index y,a.point y,a.point_mem y⟩
  have eq := c.linearization_chart (c.adm h) x v
  rw [c.metric_coord,c.metricDirection_apply] at eq
  simpa only [x,a.point_eq] using! eq

end

namespace SliceGeometry
variable [Nonempty X] [CompleteSpace E] [CompleteSpace F] (s : c.SliceGeometry) {u : E}
include s

theorem log_sub (hu : u ∈ P.U) (k : ℝ) : log (u - k • P.one) = log u := by
  have l : log (u - k • P.one) = c.canonicalLog (u - k • P.one) := c.log_eq (s.sub_mem hu k)
  have r : log u = c.canonicalLog u := c.log_eq hu
  rw [l, r, s.unit_eq, c.log_sub (c.domain_eq.subset hu)]

theorem linearization_split (h : H) (v : E) :
    s.spaces.split h (fderiv ℝ log (c.coord h) v) = (P.lap (c.coord h) v,0) := by
  apply (s.spaces.split h).symm.injective
  rw [ContinuousLinearEquiv.symm_apply_apply]
  exact c.sep _ _ fun y => (c.linearization_coord h v y).trans (s.spaces.lap h v y).symm

end SliceGeometry
end PCF.Flow.CoverModel

