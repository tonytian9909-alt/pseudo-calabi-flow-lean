module

public import PCF.Equation.PointwiseFlow
public import PCF.Equation.NormalizedValue
public import Kahler.RechartJoint

/-! # The scalar flow on the original complex charts

The conditions make sense without a chart on the Banach space of states.
Strong uniqueness is retained separately in `CoverChart.GlobalSolution`.
-/
@[expose] public section
namespace PCF.Flow
open Kahler MeasureTheory Set
open scoped ContDiff

variable {X κ : Type*} [MetricSpace X] [Fintype κ] [MeasurableSpace X] [BorelSpace X]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ν : Measure (Fin n → ℂ)} [ν.IsAddHaarMeasure]

/-- The equation holds at the initial time in the right derivative sense.
At every represented slice the energy is evaluated in the original class. -/
structure GeometricSolution (b : a.Potential) (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]
    (φ : X → ℝ) (U : ℝ → X → ℝ) : Prop where
  initial : U 0 = φ
  continuous : ContinuousOn (fun z : ℝ × X => U z.1 z.2) (Ici 0 ×ˢ univ)
  smooth : ∀ i, ContDiffOn ℝ ∞ (fun z : ℝ × (Fin n → ℂ) => U z.1 (a.e i z.2))
    (Ioi 0 ×ˢ (a.e i).source)
  equation : ∀ t ∈ Ici 0, ScalarFlowAt b ν U t (Ici 0)
  conserved : ∀ {u₀ : a.Potential}, b.Represents u₀ φ →
    ∀ t ∈ Ici 0, ∀ {v}, b.Represents v (U t) →
      b.aubinMabuchi ν v (U t) = b.aubinMabuchi ν u₀ φ

variable {b : a.Potential} {φ : X → ℝ} {U : ℝ → X → ℝ}

theorem GeometricSolution.of_rechart {J : Type*} [Fintype J] (r : a.Rechart J)
    (sol : GeometricSolution (r.pull b) ν φ U) : GeometricSolution b ν φ U where
  initial := sol.initial
  continuous := sol.continuous
  smooth := (r.joint_iff le_rfl _ U).mp sol.smooth
  equation t ht := (ScalarFlowAt.rechart_iff r b ν U t _).mp (sol.equation t ht)
  conserved := by
    intro u₀ p t ht v q
    simpa only [r.aubinMabuchi] using sol.conserved (r.represents p) t ht (r.represents q)

theorem GeometricSolution.slice (sol : GeometricSolution b ν φ U)
    {t : ℝ} (ht : 0 < t) : a.SmoothScalar (U t) :=
  fun i => (sol.smooth i).comp (f := fun y => (t,y))
    (contDiffOn_const.prodMk contDiffOn_id) (fun _ hy => ⟨ht,hy⟩)

variable {H E F : Type*} [CompactSpace X] [Nonempty X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ι : E →L[ℝ] F} {c : CoverChart H a ι} (d : c.ContinuationData ν)

include d in
theorem CoverChart.GlobalSolution.geometric {z : E} {u : ℝ → E}
    (sol : c.GlobalSolution ν z u) (init : (fun x => c.ev x (ι z)) = φ)
    (rep : ∃ u₀, c.family.b.Represents u₀ φ)
    (energy : ∀ t ∈ Ici 0, d.cover.energy (u t) = d.cover.energy z) :
    GeometricSolution c.family.b ν φ (fun t x => c.ev x (ι (u t))) := by
  subst φ
  obtain ⟨u₀,p⟩ := rep
  have atZero : z ∈ c.domain := sol.1 ▸ sol.2.1.2.1 (show (0 : ℝ) ∈ Ici 0 from le_rfl)
  refine ⟨by rw [sol.1],?_,sol.2.2.2,?_,?_⟩
  · have ct : ContinuousOn (fun t => c.scalar (ι (u t))) (Ici 0) :=
      c.scalar.continuous.comp_continuousOn (ι.continuous.comp_continuousOn sol.2.1.1)
    have fst : MapsTo Prod.fst (Ici (0 : ℝ) ×ˢ (univ : Set X)) (Ici 0) := fun _ hz => hz.1
    exact (ct.comp continuousOn_fst fst).eval continuousOn_snd
  · intro t ht
    rcases eq_or_lt_of_le (mem_Ici.mp ht) with h|h
    · subst t
      apply sol.2.1.scalarFlowAt_of_represents ht (g := u₀)
      rw [sol.1]
      exact p
    exact sol.2.1.scalarFlowAt ht (fun i => (sol.slice h i).of_le (by simp))
  · intro g q t ht k s
    exact (d.energy_of_represents (sol.2.1.2.1 ht) s).symm.trans
      ((energy t ht).trans (d.energy_of_represents atZero q))

end PCF.Flow
