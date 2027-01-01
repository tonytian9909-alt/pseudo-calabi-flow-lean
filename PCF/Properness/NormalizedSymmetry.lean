module

public import PCF.Equation.Poisson.CanonicalFlow
public import PCF.Properness.NormalizedDistance
public import PCF.Properness.CoverAction
public import PCF.C0Estimate.StaticReferences
public import Kahler.CoverAutomorphism

/-! # One normalized action for window estimates and convergence -/
@[expose] public section
noncomputable section
namespace PCF.Flow.NormalizedChart
open Kahler MeasureTheory

variable {X κ : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] {n : ℕ} {a : ComplexCover (Fin n) κ X}
  {b : a.Potential} {ν : Measure (Fin n → ℂ)} [ν.IsAddHaarMeasure]
  {hd : b.BackgroundDistance} {hb : b.Smooth} {hn : 0 < n}
  {β : ℝ} {pos : 0 < β} {lt : β < 1}

/-- The action lives on the zero-energy slice with the ambient path
pseudodistance. The comparison theorem is used only to compare d₁ and J. -/
def coverAction (heat : (chart b ν hd hb hn pos lt).FrozenHeat)
    (preserves : ∀ g : a.Aut₀, b.PreservesClass (fun x => g • x))
    (lo : Kahler.External.DarvasLower b ν) :
    let c := chart b ν hd hb hn pos lt
    let m := c.canonicalModel ν (Classical.arbitrary X) (smoothGeometry ν b hd hb hn pos lt) heat
    letI := pathMetric b ν
    letI := action ν (b.aut₀Action preserves) hd.connected
    m.Action a.Aut₀ (origin b ν) := by
  intro c m
  let symmetry := b.aut₀Action preserves
  let := pathMetric b ν
  let := action ν symmetry hd.connected
  let transform : m.Pullback a.Aut₀ (origin b ν) :=
    { pre := fun g x => g⁻¹ • x
      hol := fun g => symmetry.hol g⁻¹
      bij := fun g => MulAction.bijective g⁻¹
      zero := fun _ => rfl
      potentialClass := pull_class ν symmetry hd.connected
      background := pull_background ν symmetry }
  exact { toPullback := transform
          isom := isometry ν symmetry hd.connected (transform.potential (normalized b ν))
          darvas := darvas b ν lo m.invariant }

end PCF.Flow.NormalizedChart
