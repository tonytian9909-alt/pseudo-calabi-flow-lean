module

public import PCF.Properness.CoverPull
public import PCF.Properness.PullRegularity
public import PCF.Dissipation.SpeedNatural
public import Kahler.CoverJacobianBound
public import Kahler.JacobianAlpha

/-! # The geometric change-of-variables data for the properness argument

The fixed Ricci bounds use the same coefficient as the moment estimate.
Only the upper bound needs to be pulled to the transformed background.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow.CoverModel
open Kahler MeasureTheory Set
open scoped ComplexOrder

variable {H X κ E F : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] [Nonempty X] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ν : Measure (Fin n → ℂ)} [haar : ν.IsAddHaarMeasure]
  {A : PCF.ParabolicTheory.Operator E F} {G : Type*} [Group G] [MulAction G H]
  {c : CoverModel H a ν A} {base : H}

namespace Pullback
variable (d : c.Pullback G base) (normal : c.charts.Normalized ν (haar := haar))
include d

include normal in
theorem continuous_action (g : G) :
    letI := TopologicalSpace.induced c.coord inferInstance
    Continuous (fun h : H => g • h) :=
  c.continuous_transform (d.hol g) (d.potential normal g)

theorem velocity (g : G) (h : H) :
    c.model.flowSpeed (g • h) = c.model.flowSpeed h ∘ d.pre g :=
  c.charts.velocity_pull ν (haar := haar) c.mean c.centered c.distance.connected
    (d.hol g) (d.bij g) (d.moving g h)

include normal in
/-- A fixed automorphism acts on solutions on every time set, including
at one-sided endpoints. The extra background potential is time independent. -/
theorem solution (g : G) {φ : ℝ → H} {I : Set ℝ} (sol : c.model.Solution φ I) :
    c.model.Solution (fun t => g • φ t) I := by
  refine ⟨c.smooth_transform (d.hol g) (d.potential normal g) sol.1, ?_⟩
  intro t ht x
  change HasDerivWithinAt (fun s => c.family.φ (g • φ s) x)
    (c.model.flowSpeed (g • φ t) x) I t
  have eq : (fun s => c.family.φ (g • φ s) x) =
      fun s => c.family.φ (g • base) x + c.family.φ (φ s) (d.pre g x) :=
    funext fun s => d.potential normal g (φ s) x
  rw [d.velocity, eq]
  exact (sol.2 t ht (d.pre g x)).const_add _

end Pullback

variable [PseudoMetricSpace H]

structure Action (c : CoverModel H a ν A) (G : Type*) [Group G] [MulAction G H]
    (base : H) extends c.Pullback G base where
  isom : ∀ g : G, ∀ x y : H, dist (g • x) (g • y) = dist x y
  darvas : Kahler.External.Darvas (fun h => c.model.mean (c.model.potential h)) (dist base)

namespace Action
variable (d : c.Action G base) (normal : c.charts.Normalized ν (haar := haar))
  (lower : c.charts.RicciLower)
  (upper : ∀ i y, y ∈ (a.e i).source →
    ((c.A : ℂ) • c.family.b.metric i y - c.family.b.chartRicci i y).PosSemidef)

include d normal in
theorem laws : ActionLaws G c.model where
  isom := d.isom
  pull g _ := d.toPullback.solution normal g
  invariant := d.toPullback.invariant normal

include d lower upper in
theorem traceLower (g : G) :
    ∃ f, c.model.solves base (c.model.jacobianPotential (g • base)) f ∧
      ∀ x, -(2 * c.model.A * c.model.n) ≤ f x := by
  let h := g • base
  have rep : c.family.b.Represents (c.family.u base) 0 := by
    rw [← show c.family.φ base = 0 from funext d.zero]
    exact c.family.represents base
  refine ⟨(c.family.u base).laplacian (c.model.jacobianPotential h), ⟨?_, rfl⟩, ?_⟩
  · exact fun i => (c.charts.smoothF h i).add
      (contDiffOn_const.mul (c.charts.smoothPotential h i))
  · intro x
    rw [rep.laplacian_eq_of_zero]
    have b := (c.family.represents h).jacobian_laplacian_lower
      (A := c.A) lower ((d.metric g base).ricciUpper upper) x
    rw [Fintype.card_fin] at b
    exact b

def geometry : ChangeGeometry G c.model base where
  pre := d.pre
  contPre g := (d.hol g).continuous
  zero := d.zero
  potential := d.toPullback.potential normal
  density := d.toPullback.density
  substitution g f hf := (c.family.movingIntegral ν (g • base) (f ∘ d.pre g)).symm.trans
    (d.substitution g f hf)

/-- The same alpha invariant already used in the finite-time argument
controls all transformed background potentials at once. -/
def change (alpha : AlphaInvariant c.model.mean (a.UpperTest c.family.b.metric)) :
    ChangeInputs G c.model base := by
  refine ChangeInputs.of_bound (d.geometry normal) d.darvas ?_
  obtain ⟨L,bound⟩ := c.family.b.jacobian_upper ν c.positive lower alpha
  exact ⟨L,fun g x => bound _ _ (c.family.represents (g • base)) ((d.metric g base).ricciUpper upper) x⟩

end Action
end PCF.Flow.CoverModel
