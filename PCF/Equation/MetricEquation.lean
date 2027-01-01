module

public import PCF.Equation.InducedMetric
public import Kahler.JointHessian
public import Kahler.HessianTime
public import Kahler.OriginalScalar

/-! # Pseudo-Calabi flow stated on a family of metrics

The trace equation is imposed directly on the coefficient matrices in
each original chart. Neither a family of potentials nor a choice of its
velocity occurs in the definition. The time derivative is relative to I.
-/
@[expose] public section
namespace PCF.Flow
open Kahler MeasureTheory Set
open scoped ContDiff Matrix.Norms.Operator ComplexOrder

variable {X κ : Type*} [MetricSpace X] [CompactSpace X] [ConnectedSpace X]
  [MeasurableSpace X] [BorelSpace X] {n : ℕ} {a : ComplexCover (Fin n) κ X}
  {G H : a.Form} {h : G.LocallyKahler} {ν : Measure (Fin n → ℂ)} [ν.IsAddHaarMeasure]
  {g : ℝ → a.Form} {U : ℝ → X → ℝ} {I : Set ℝ}

local notation "W" => Fin n → ℂ
open Kahler.ComplexHessian Kahler.MatrixCalculus

/-- Trace of the metric velocity equals average minus scalar curvature. -/
def MetricEquationAt (h : G.LocallyKahler) (ν : Measure (Fin n → ℂ))
    [ν.IsAddHaarMeasure] (g : ℝ → a.Form) (I : Set ℝ) (t : ℝ) : Prop :=
  ∀ i y, y ∈ (a.e i).source →
    let M := (g t).coeff i y
    let D := derivWithin (fun r => (g r).coeff i y) I t
    let Ric := -gram ComplexCoordinates.X ComplexCoordinates.Y (logDet ((g t).coeff i)) y
    (M⁻¹ * D).trace.re = h.potential.meanScalar ν - (M⁻¹ * Ric).trace.re

structure MetricEvolution (h : G.LocallyKahler) (ν : Measure (Fin n → ℂ))
    [ν.IsAddHaarMeasure] (g : ℝ → a.Form) (I : Set ℝ) : Prop extends MetricPath G g I where
  equation : ∀ t ∈ I, MetricEquationAt h ν g I t

variable (cv : Convex ℝ I) (unique : UniqueDiffOn ℝ I)
  (eq : ∀ t ∈ I, HasMetric G (g t) (U t))
  (sm : ∀ i, ContDiffOn ℝ ∞ (fun z : ℝ × (Fin n → ℂ) => U z.1 (a.e i z.2))
    (I ×ˢ (a.e i).source))
include cv unique eq sm

omit [CompactSpace X] [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem metric_velocity {t : ℝ} (ht : t ∈ I) {i : κ} {y : W} (hy : y ∈ (a.e i).source) :
    derivWithin (fun s => (g s).coeff i y) I t =
      a.hessian (fun x => derivWithin (fun s => U s x) I t) i y := by
  have d := ComplexCover.hessian_hasDerivWithinAt_of_convex (a := a) (U := U) unique cv sm ht hy
  exact ((d.const_add (G.coeff i y)).congr_of_mem
    (fun r hr => (eq r hr i y hy).symm) ht).derivWithin (unique t ht)

omit [ConnectedSpace X] in
theorem metricEquationAt_iff {t : ℝ} (ht : t ∈ I) (k : (g t).LocallyKahler)
    {u : h.atlas.Potential} (rep : h.potential.Represents u (U t)) :
    MetricEquationAt h ν g I t ↔
      ∀ x, u.laplacian (fun z => derivWithin (fun s => U s z) I t) x =
        h.potential.meanScalar ν - u.scalarCurvature x := by
  let v := fun x => derivWithin (fun s => U s x) I t
  have reg : a.Twice v := fun i =>
    (ComplexCover.time_velocity_smooth (a := a) (U := U) unique sm t ht i).of_le (by simp)
  have coeff (i) (y) (hy : y ∈ (h.atlas.e i).source) :
      u.metric i y = (g t).coeff (h.old i) y :=
    (h.represented_metric rep hy).trans (eq t ht _ _ (h.mem hy))
  have chart (i) (y) (hy : y ∈ (a.e i).source) :
      u.laplacian v (a.e i y) =
        (((g t).coeff i y)⁻¹ * derivWithin (fun s => (g s).coeff i y) I t).trace.re := by
    rw [metric_velocity cv unique eq sm ht hy,h.laplacian_chart coeff reg hy]
  constructor
  · intro e x
    have val : u.laplacian v (a.e (a.index x) (a.point x)) =
        h.potential.meanScalar ν - u.scalarCurvature (a.e (a.index x) (a.point x)) := by
      rw [chart _ _ (a.point_mem x),h.scalar_chart k coeff (a.point_mem x)]
      exact e _ _ (a.point_mem x)
    rw [a.point_eq] at val
    exact val
  · intro p i y hy
    have val := p (a.e i y)
    change u.laplacian v _ = _ at val
    rw [chart _ _ hy,h.scalar_chart k coeff hy] at val
    exact val

omit [ConnectedSpace X] in
/-- On a given smooth lift, the metric equation determines exactly the
scalar equation up to the time-dependent additive constant. -/
theorem metricEvolution_iff (path : MetricPath G g I) :
    MetricEvolution h ν g I ↔ CurvaturePath h.potential ν U I := by
  constructor
  · intro e
    refine ⟨(h.compatible.joint_iff le_rfl I U).mpr sm,fun t ht => ?_⟩
    have reg : a.SmoothScalar (U t) := ComplexCover.regular_slice (u := U) sm ht
    obtain ⟨u,rep⟩ := h.represented (φ := U t) (fun i => (reg i).of_le (by simp))
      (fun i y hy => (eq t ht i y hy).symm ▸ (path.kahler t ht).positive i y hy)
    have vel := ComplexCover.time_velocity_smooth (a := a) (U := U) unique sm t ht
    refine ⟨u,fun x => derivWithin (fun s => U s x) I t,rep,
      (fun i => ((h.compatible.smoothScalar_iff.mpr vel) i).of_le (by simp)),?_,?_⟩
    · exact (metricEquationAt_iff cv unique eq sm ht (path.kahler t ht) rep).mp (e.equation t ht)
    · exact (a.time_regular_within (φ := U) unique (fun i => (sm i).of_le (by simp))).2 t ht
  · intro p
    refine ⟨path,fun t ht => ?_⟩
    obtain ⟨u,v,atTime⟩ := p.equation t ht
    apply (metricEquationAt_iff cv unique eq sm ht (path.kahler t ht) atTime.represented).mpr
    have velocity : (fun x => derivWithin (fun s => U s x) I t) = v :=
      funext fun x => (atTime.velocity x).derivWithin (unique t ht)
    rw [velocity]
    exact atTime.poisson

omit eq sm

omit [ConnectedSpace X] in
theorem CurvaturePath.metricEvolution (p : CurvaturePath h.potential ν U I) :
    ∃ g : ℝ → a.Form, MetricEvolution h ν g I ∧ ∀ t ∈ I, HasMetric G (g t) (U t) := by
  obtain ⟨g,path,eq⟩ := p.induced h.coeff_smooth
  exact ⟨g,(metricEvolution_iff cv unique eq (h.compatible.joint (u := U) le_rfl p.smooth)
    path).mpr p,eq⟩

/-- No potential or regularity of a chosen primitive is assumed for the
competing metric curve. -/
theorem MetricEvolution.curvaturePath (e : MetricEvolution h ν g I)
    (hd : h.potential.BackgroundDistance) (hn : 0 < n)
    {β : ℝ} (pos : 0 < β) (lt : β < 1)
    (heat : h.potential.HeatExistence) (est : Schauder.WholeSpace (Fin n → ℂ) β) :
    ∃ U, CurvaturePath h.potential ν U I ∧ ∀ t ∈ I, HasMetric G (g t) (U t) := by
  obtain ⟨U,eq,_,sm⟩ := e.toMetricPath.lift h ν hd hn pos lt heat est cv unique
  exact ⟨U,(metricEvolution_iff cv unique eq sm e.toMetricPath).mp e,eq⟩

omit cv unique

/-- Uniqueness in coefficient form. Off-source extensions of coefficient
matrices need not agree. All paths are in the specified de Rham class. -/
structure UniqueMetricEvolution (h : G.LocallyKahler) (ν : Measure (Fin n → ℂ))
    [ν.IsAddHaarMeasure] (H : a.Form) (g : ℝ → a.Form) : Prop where
  initial : ∀ i y, y ∈ (a.e i).source → (g 0).coeff i y = H.coeff i y
  path : MetricEvolution h ν g (Ici 0)
  compare : ∀ I : Set ℝ, Convex ℝ I → UniqueDiffOn ℝ I → 0 ∈ I → I ⊆ Ici 0 →
    ∀ k, MetricEvolution h ν k I →
    (∀ i y, y ∈ (a.e i).source → (k 0).coeff i y = H.coeff i y) →
    ∀ t ∈ I, ∀ i y, y ∈ (a.e i).source → (g t).coeff i y = (k t).coeff i y

end PCF.Flow
