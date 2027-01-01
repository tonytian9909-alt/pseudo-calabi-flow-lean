module

public import PCF.Equation.Poisson.CanonicalLog

/-! # Chart Hessians of Banach coordinates

The test points retain the chart and its source condition. Determinants
are compared to the background in the same chart, so no preferred frames
or unit determinant normalization are required.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow
open Kahler ComplexHessian
open PotentialChart (complexify)
open scoped ComplexOrder

abbrev Site {n : ℕ} {κ X : Type*} [TopologicalSpace X] (a : ComplexCover (Fin n) κ X) :=
  Σ i : κ, ↥(a.e i).source

namespace CoverChart
variable {H X κ E F : Type*} [MetricSpace X] [CompactSpace X] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ι : E →L[ℝ] F} (c : CoverChart H a ι)

def metric (s : Site a) (u : E) :=
  gram ComplexCoordinates.X ComplexCoordinates.Y
    (complexify (c.family.b.v s.1 + (fun x => c.ev x (ι u)) ∘ a.e s.1)) s.2.val

omit [CompactSpace X] in
theorem represents_of_pos {u : E} (hs : a.SmoothScalar (fun x => c.ev x (ι u)))
    (pos : ∀ s, (c.metric s u).PosDef) :
    ∃ g, c.family.b.Represents g (fun x => c.ev x (ι u)) :=
  ⟨_, c.family.b.represents_add _ (fun i => (hs i).of_le (by simp))
    (fun i y hy => pos ⟨i,y,hy⟩)⟩

omit [CompactSpace X] in
theorem metric_of_represents {u : E} {g : a.Potential}
    (h : c.family.b.Represents g (fun x => c.ev x (ι u))) (s : Site a) :
    c.metric s u = g.metric s.1 s.2.val := by
  apply gram_congr
  filter_upwards [(a.e s.1).open_source.mem_nhds s.2.property] with y hy
  exact congrArg Complex.ofReal (sub_eq_iff_eq_add'.mp (h s.1 y hy)).symm

theorem metric_coord (h : H) (s : Site a) :
    c.metric s (c.coord h) = (c.family.u h).metric s.1 s.2.val := by
  apply c.metric_of_represents
  rw [show (fun x => c.ev x (ι (c.coord h))) = c.family.φ h from funext (c.potential h)]
  exact c.family.represents h

theorem metric_det (h : H) (s : Site a) :
    (c.metric s (c.coord h)).det.re =
      Real.exp (c.family.F h (a.e s.1 s.2.val)) * (c.family.b.metric s.1 s.2.val).det.re := by
  rw [c.metric_coord]
  exact (c.family.b.exp_ratio_mul (c.family.u h) s.2.property).symm

end CoverChart
end PCF.Flow
