module

public import PCF.Equation.Poisson.CanonicalLaplacian
public import PCF.Equation.Poisson.CanonicalRicci
import Kahler.CoverShift

/-! # The positive cone and scalar fields modulo constant shifts -/
@[expose] public section
namespace PCF.Flow.CoverChart
open Kahler MeasureTheory ComplexCoordinates

variable {H X κ E F : Type*} [MetricSpace X] [CompactSpace X] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ι : E →L[ℝ] F} (c : CoverChart H a ι)
  {u : E}

section
omit [CompactSpace X]

theorem ev_sub (u : E) (k : ℝ) (x : X) :
    c.ev x (ι (u - k • c.unit)) = c.ev x (ι u) - k := by
  rw [map_sub, map_smul, map_sub, map_smul, c.ev_unit, smul_eq_mul, mul_one]

theorem metric_sub (s : Site a) (u : E) (k : ℝ) :
    c.metric s (u - k • c.unit) = c.metric s u := by
  rw [c.metric_split, c.metric_split]
  simp_rw [c.ev_sub]
  exact congrArg (c.family.b.metric s.1 s.2.val + ·) (congrFun
    (ComplexHessian.gram_complexify_sub_const ComplexCoordinates.X Y
      ((fun x => c.ev x (ι u)) ∘ a.e s.1) k) s.2.val)

theorem sub_mem (hu : u ∈ c.domain) (k : ℝ) : u - k • c.unit ∈ c.domain := by
  rw [c.domain_iff]
  intro s
  rw [c.metric_sub]
  exact (c.domain_iff u).mp hu s

theorem site_ext {f g : F}
    (e : ∀ s : Site a, c.ev (a.e s.1 s.2) f = c.ev (a.e s.1 s.2) g) : f = g := by
  apply c.lower.sep
  intro x
  simpa only [a.point_eq] using e ⟨a.index x,a.point x,a.point_mem x⟩

end

theorem log_sub (hu : u ∈ c.domain) (k : ℝ) :
    c.canonicalLog (u - k • c.unit) = c.canonicalLog u := by
  apply c.site_ext
  intro s
  rw [c.log_chart (c.sub_mem hu k), c.log_chart hu, c.metric_sub]

theorem lap_sub (hu : u ∈ c.domain) (k : ℝ) : c.lap (u - k • c.unit) = c.lap u := by
  apply ContinuousLinearMap.ext
  intro v
  apply c.site_ext
  intro s
  rw [c.lap_chart (c.sub_mem hu k), c.lap_chart hu, c.metric_sub]

theorem ricci_chart (hu : u ∈ c.domain) (s : Site a) :
    c.ev (a.e s.1 s.2) (c.canonicalRicci u) =
      MatrixCalculus.relativeReal (c.metric s u) (c.family.b.chartRicci s.1 s.2) := by
  rw [c.canonicalRicci_apply hu, c.ricciSource_chart _ s.2.property, c.metric_split]
  rfl

theorem ricci_sub (hu : u ∈ c.domain) (k : ℝ) :
    c.canonicalRicci (u - k • c.unit) = c.canonicalRicci u := by
  apply c.site_ext
  intro s
  rw [c.ricci_chart (c.sub_mem hu k), c.ricci_chart hu, c.metric_sub]

end PCF.Flow.CoverChart
