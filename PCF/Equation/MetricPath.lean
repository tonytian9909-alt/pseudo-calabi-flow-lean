module

public import PCF.Equation.Poisson.JointPoisson
public import PCF.Equation.HasMetric
public import PCF.Equation.CurvaturePath
public import PCF.ShortTime.ChartHeat
public import PCF.Equation.Charts.NormalizedChart
public import PCF.Equation.Poisson.BackgroundPoisson
public import Kahler.ExactPotential
import Mathlib.Tactic.Choose

/-! # A smooth family of scalar potentials for a family of metrics

The exactness witness is chosen separately at every time. We neither
differentiate that witness nor assume any continuity of its choice.
The fixed background mean removes the kernel of the trace equation.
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

/-- Smooth metrics in a given class, on the original possibly infinite atlas. -/
structure MetricPath (G : a.Form) (g : ℝ → a.Form) (I : Set ℝ) : Prop where
  kahler : ∀ t ∈ I, (g t).LocallyKahler
  same : ∀ t ∈ I, Nonempty ((g t).diff G).DeRhamPrimitive
  smooth : ∀ i, ContDiffOn ℝ ∞ (fun z : ℝ × W => (g z.1).coeff i z.2)
    (I ×ˢ (a.e i).source)

namespace MetricPath

theorem centered (path : MetricPath G g I)
    (h : G.LocallyKahler) (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]
    (solve : h.potential.ClassicalPoisson ν) (t : ℝ) (ht : t ∈ I) :
    ∃ φ, a.SmoothScalar φ ∧ HasMetric G (g t) φ ∧
      (∫ x, φ x ∂h.potential.probability ν) = 0 := by
  obtain ⟨φ,sm,e⟩ := h.potential_of_same_class (path.kahler t ht) solve (path.same t ht)
  let d := ∫ x, φ x ∂h.potential.probability ν
  have cont : Continuous φ := a.continuous_test (fun i => (sm i).of_le (by simp))
  have int : Integrable φ (h.potential.probability ν) :=
    cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨fun x => φ x - d,fun i => (sm i).sub contDiffOn_const,
    HasMetric.shift (G := G) (H := g t) e d,?_⟩
  rw [integral_sub int (integrable_const _), integral_const, probReal_univ, one_smul]
  exact sub_self _

omit [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- The regularity of the Hessian is independent of the scalar gauge. -/
theorem hessian (path : MetricPath G g I) (h : G.LocallyKahler)
    (eq : ∀ t ∈ I, HasMetric G (g t) (U t))
    (i : h.centers) (j k : Fin n) :
    ContDiffOn ℝ ∞ (fun z : ℝ × W => h.atlas.hessian (U z.1) i z.2 j k)
      (I ×ˢ (h.atlas.e i).source) := by
  have family := (path.smooth (h.old i)).mono
    (prod_mono (Subset.rfl : I ⊆ I) (fun _ hy => h.mem (i := i) hy))
  have fixed : ContDiffOn ℝ ∞ (h.potential.metric i) (h.atlas.e i).source := by
    intro y hy
    have d := (PotentialChart.smooth_complexify (h.smooth i)).contDiffAt
      ((h.atlas.e i).open_source.mem_nhds hy)
    exact (ComplexHessian.contDiff_gram ComplexCoordinates.X ComplexCoordinates.Y d
      (m := ∞) (by simp)).contDiffWithinAt
  have base : ContDiffOn ℝ ∞ (fun z : ℝ × W => h.potential.metric i z.2)
      (I ×ˢ (h.atlas.e i).source) := fixed.comp contDiffOn_snd (fun _ hz => hz.2)
  refine (MatrixCalculus.contDiffOn_entries.mp (family.sub base) j k).congr ?_
  rintro ⟨t,y⟩ ⟨ht,hy⟩
  change a.hessian (U t) (h.old i) y j k = ((g t).coeff (h.old i) y - h.potential.metric i y) j k
  rw [h.metric hy, ← eq t ht _ _ (h.mem hy),add_sub_cancel_left]

/-- Smooth lifting on every original chart, including the ends of I.
Only the fixed background heat and Schauder inputs are used. -/
theorem lift (path : MetricPath G g I) (h : G.LocallyKahler)
    (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]
    (hd : h.potential.BackgroundDistance) (hn : 0 < n)
    {β : ℝ} (pos : 0 < β) (lt : β < 1)
    (heat : h.potential.HeatExistence) (est : Schauder.WholeSpace (Fin n → ℂ) β)
    (cv : Convex ℝ I) (unique : UniqueDiffOn ℝ I) :
    ∃ U : ℝ → X → ℝ, (∀ t ∈ I, HasMetric G (g t) (U t)) ∧
      (∀ t ∈ I, (∫ x, U t x ∂h.potential.probability ν) = 0) ∧
      ∀ i, ContDiffOn ℝ ∞ (fun z : ℝ × W => U z.1 (a.e i z.2))
        (I ×ˢ (a.e i).source) := by
  let c := NormalizedChart.chart h.potential ν hd h.smooth hn pos lt
  have frozen := c.frozen_of_schauder heat est
  have solve : h.potential.ClassicalPoisson ν := c.background_poisson ν frozen
  choose! U sm eq mean using path.centered h ν solve
  refine ⟨U,eq,mean,h.compatible.joint (u := U) le_rfl ?_⟩
  exact c.joint_of_hessian ν (c.solvable_of_heat ν frozen)
    (NormalizedChart.smoothGeometry ν _ hd h.smooth hn pos lt) cv unique
    (fun t ht => h.compatible.smoothScalar_iff.mpr (sm t ht)) mean (path.hessian h eq)

end MetricPath
end PCF.Flow
