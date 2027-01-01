module

public import PCF.Equation.CurvaturePath
public import PCF.Equation.Charts.NormalizedChart
public import PCF.Equation.Poisson.CanonicalFlow
public import Kahler.RechartDistance
import Kahler.RechartJoint
import Kahler.RechartNormalization
import PCF.CkAlphaEstimate.Endpoint
import PCF.ShortTime.GeometricUniqueness
import Mathlib.Tactic.Choose

/-! # From a smooth path in the zero-energy slice to the moment model

All identifications are on the given time interval. In particular, a
half-open interval needs no extension across its missing endpoint.
-/
@[expose] public section
namespace PCF.Flow
open Kahler MeasureTheory Set
open scoped ContDiff

variable {X κ : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] {n : ℕ} {a : ComplexCover (Fin n) κ X}
  {ν : Measure (Fin n → ℂ)} [ν.IsAddHaarMeasure] {U : ℝ → X → ℝ} {I : Set ℝ}

section Coordinates
variable {H E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : E →L[ℝ] F} {c : CoverChart H a ι}

/-- A scalar flow with prescribed states already has the regularity
required by the model. The velocity is identified through the same
Poisson operator as in the local problem. -/
theorem CoverChart.solution_of_scalarFlow (x₀ : X) (sm : c.SmoothGeometry)
    (heat : c.FrozenHeat)
    (zero : ∀ h, c.family.b.aubinMabuchi ν (c.family.u h) (c.family.φ h) = 0)
    (cv : Convex ℝ I) (unique : UniqueDiffOn ℝ I)
    (reg : ∀ i, ContDiffOn ℝ ∞ (fun z : ℝ × (Fin n → ℂ) => U z.1 (a.e i z.2))
      (I ×ˢ (a.e i).source))
    (eq : ∀ t ∈ I, ScalarFlowAt c.family.b ν U t I)
    {φ : ℝ → H} (value : ∀ t ∈ I, c.family.φ (φ t) = U t) :
    (c.canonicalModel ν x₀ sm heat).model.Solution φ I := by
  let := c.completeStrong
  let := c.completeWeak
  obtain ⟨v,ev,read⟩ := CoverChart.lift_scalarFlow (c := c) sm.background cv unique reg eq
  have sol := (c.evolves_iff ν x₀ heat v I).mp ev
  have coord : EqOn (c.coord ∘ φ) v I := by
    intro t ht
    apply c.coordinates.injective
    apply c.lower.sep
    intro x
    exact (c.potential _ x).trans ((congrFun (value t ht) x).trans (read t ht x).symm)
  have strong := sol.congr coord.symm
  refine ⟨⟨strong.cont, fun t ht => (strong.deriv t ht).differentiableWithinAt, ?_⟩, ?_⟩
  · intro i
    refine (((reg i).of_le (by simp : (4 : WithTop ℕ∞) ≤ ∞)).mono
      (prod_mono interior_subset Subset.rfl)).congr ?_
    exact fun z hz => congrFun (value z.1 (interior_subset hz.1)) _
  · intro t ht x
    let d := (c.canonicalGeometry ν x₀ sm heat zero).data (c.cauchy ν x₀ heat)
    rw [← d.realization.velocity]
    refine ((c.ev x).hasFDerivAt.comp_hasDerivWithinAt t (strong.deriv t ht)).congr_of_mem ?_ ht
    exact fun s _ => (c.potential (φ s) x).symm

end Coordinates

namespace NormalizedChart

/-- Use the fixed heat problem on the background before choosing any
moment order, solution, or continuation criterion. -/
noncomputable abbrev momentModel (b : a.Potential) (ν : Measure (Fin n → ℂ))
    [ν.IsAddHaarMeasure] (hd : b.BackgroundDistance) (hb : b.Smooth) (hn : 0 < n)
    {β : ℝ} (pos : 0 < β) (lt : β < 1) (heat : (chart b ν hd hb hn pos lt).FrozenHeat) :=
  (chart b ν hd hb hn pos lt).canonicalModel ν (Classical.arbitrary X)
    (smoothGeometry ν b hd hb hn pos lt) heat

variable {b : a.Potential} {hd : b.BackgroundDistance} {hb : b.Smooth}
  {hn : 0 < n} {β : ℝ} {pos : 0 < β} {lt : β < 1}

omit [CompactSpace X] [Nonempty X] in
theorem mem_potentials (path : CurvaturePath b ν U I) (level : EnergyLevel b ν U I 0)
    {t : ℝ} (ht : t ∈ I) : U t ∈ potentials b ν := by
  obtain ⟨u,_,e⟩ := path.equation t ht
  exact ⟨ComplexCover.regular_slice (u := U) path.smooth ht,
    u,e.represented,level t ht u e.represented⟩

theorem momentModel_density (heat : (chart b ν hd hb hn pos lt).FrozenHeat) (h : State b ν) :
    (momentModel b ν hd hb hn pos lt heat).model.F h = b.relativeDensity h.val :=
  ((family b ν).represents h).relativeDensity_eq_ratio.symm

/-- Only values of the scalar path on I enter the choice of states. -/
theorem solution_of_scalar (heat : (chart b ν hd hb hn pos lt).FrozenHeat)
    (cv : Convex ℝ I) (unique : UniqueDiffOn ℝ I)
    (reg : ∀ i, ContDiffOn ℝ ∞ (fun z : ℝ × (Fin n → ℂ) => U z.1 (a.e i z.2))
      (I ×ˢ (a.e i).source))
    (eq : ∀ t ∈ I, ScalarFlowAt b ν U t I) (mem : MapsTo U I (potentials b ν)) :
    ∃ φ : ℝ → State b ν, (momentModel b ν hd hb hn pos lt heat).model.Solution φ I ∧
      ∀ t ∈ I, (φ t).val = U t ∧
        (momentModel b ν hd hb hn pos lt heat).model.F (φ t) = b.relativeDensity (U t) := by
  have state (t : ℝ) (ht : t ∈ I) : ∃ h : State b ν, h.val = U t := ⟨⟨_,mem ht⟩,rfl⟩
  choose! φ val using state
  refine ⟨φ,CoverChart.solution_of_scalarFlow (Classical.arbitrary X)
    (smoothGeometry ν b hd hb hn pos lt) heat (normalized b ν) cv unique reg eq val,?_⟩
  intro t ht
  refine ⟨val t ht,?_⟩
  rw [momentModel_density heat, val t ht]

/-- Lift the actual potentials, without subtracting a time-dependent
constant. In particular their values at the initial endpoint agree. -/
theorem solution_of_curvature (heat : (chart b ν hd hb hn pos lt).FrozenHeat)
    (path : CurvaturePath b ν U I) (level : EnergyLevel b ν U I 0)
    (cv : Convex ℝ I) (unique : UniqueDiffOn ℝ I) :
    ∃ φ : ℝ → State b ν, (momentModel b ν hd hb hn pos lt heat).model.Solution φ I ∧
      ∀ t ∈ I, (φ t).val = U t ∧
        (momentModel b ν hd hb hn pos lt heat).model.F (φ t) = b.relativeDensity (U t) :=
  solution_of_scalar heat cv unique path.smooth (path.scalar cv unique level)
    (fun _ ht => mem_potentials path level ht)

/-- Use the fixed ball refinement for the estimates and read both the
potential and the logarithmic volume ratio in the original coordinates. -/
theorem solution_onBalls
    (heat : (chart b.onBalls ν hd.onBalls hb.onBalls hn pos lt).FrozenHeat)
    (path : CurvaturePath b ν U I) (level : EnergyLevel b ν U I 0)
    (cv : Convex ℝ I) (unique : UniqueDiffOn ℝ I) :
    ∃ φ : ℝ → State b.onBalls ν,
      (momentModel b.onBalls ν hd.onBalls hb.onBalls hn pos lt heat).model.Solution φ I ∧
      ∀ t ∈ I, (φ t).val = U t ∧
        (momentModel b.onBalls ν hd.onBalls hb.onBalls hn pos lt heat).model.F (φ t) =
          b.relativeDensity (U t) := by
  let r := a.ballRechart
  have scalar := path.scalar cv unique level
  have s (t : ℝ) (ht : t ∈ I) := (ScalarFlowAt.rechart_iff r b ν U t I).mpr (scalar t ht)
  obtain ⟨φ,sol,read⟩ := solution_of_scalar heat cv unique
    ((r.joint_iff le_rfl I U).mpr path.smooth) s
    (fun _ ht => (r.energy_iff ν b _ 0).mpr (mem_potentials path level ht))
  refine ⟨φ,sol,fun t ht => ⟨(read t ht).1,?_⟩⟩
  obtain ⟨u,_,e⟩ := path.equation t ht
  rw [(read t ht).2, e.represented.onBalls.relativeDensity_eq_ratio,
    e.represented.relativeDensity_eq_ratio, b.onBalls_ratio]

end NormalizedChart
end PCF.Flow
