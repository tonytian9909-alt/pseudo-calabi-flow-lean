module

public import PCF.Flow.OriginalProblem
public import Kahler.LocalKahlerRegularity
public import Kahler.ClosedForm
public import Kahler.MovingReferences
public import Kahler.MongeAmpere.W3Density
public import Kahler.Parabolic.ParabolicSchauderReference
public import Kahler.PathDistance.D1Reference
public import Kahler.Energy.CscKMinimum
public import Kahler.Energy.CscKUniqueness

/-! # The pseudo-Calabi flow from a smooth closed positive form

The original cover need not be finite. First integrate the closed form,
then construct the finite atlas, distance and initial strong representative. The
analytic inputs are uniform in the initial value. The two moving inequalities
come from one intrinsic reference chosen according to dimension.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow
open scoped ComplexOrder ContDiff
open Kahler MeasureTheory NormalizedChart

variable {X κ : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {G : a.Form} (K : G.IsKahler) (h : G.LocallyKahler)
  (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]

/-- The potential represents a positive metric on the original charts
at every time, even on charts omitted from the finite cover. -/
def FormSolution (φ : X → ℝ) (U : ℝ → X → ℝ) : Prop :=
  letI := h.potential.chartMetric
  GeometricSolution h.potential ν φ U ∧
    (∀ i, ContDiffOn ℝ ∞ (fun z : ℝ × (Fin n → ℂ) => U z.1 (a.e i z.2))
      (Set.Ioi 0 ×ˢ (a.e i).source)) ∧
    ∀ t ∈ Set.Ici (0 : ℝ), U t ∈ a.Test4 ∧ ∀ i y, y ∈ (a.e i).source →
      (G.coeff i y + a.hessian (U t) i y).PosDef

theorem formSolution_of_geometric {φ : X → ℝ} {U : ℝ → X → ℝ} :
    letI := h.potential.chartMetric
    GeometricSolution h.potential ν φ U → FormSolution h ν φ U := by
  let := h.potential.chartMetric
  intro sol
  refine ⟨sol,(h.compatible.joint_iff le_rfl (Set.Ioi (0 : ℝ)) U).mp sol.smooth,?_⟩
  intro t ht
  obtain ⟨u,rep,_⟩ := sol.equation t ht
  exact h.admissible_iff.mp ⟨u,rep⟩

variable (hn : 0 < n) {β : ℝ} (pos : 0 < β) (lt : β < 1)
  {q : ℝ} (hq : 2 * (n : ℝ) < q) (gap : β < 1 - 2 * (n : ℝ) / q)

/-- Global existence from a positive C⁴ perturbation. No properness or
class-preservation input is needed. -/
theorem global_of_form :
    let h := K.locallyKahler
    let b := h.potential
    letI := b.chartMetric
    let hd := b.chartMetric_background
    ∀ (spatial : n ≠ 1 → LCMA.SpatialInputs h.atlas)
      (curve : n = 1 → b.RiemannianHeat)
      (lunardi : Schauder.Lunardi (2*n) β)
      (ref : b.SobolevReference)
      (ch : b.ChenHeGlobal q),
      let curveHeat := fun h₁ => (curve h₁).existence hd.connected (by simpa using hn) h.smooth.metricRegular
      let est := lunardi.complex hn pos lt
      let gain := (ch.estimate.localize h.atlas.cutoffs ν).potentialEstimate ν
        hd h.smooth hn hq (pos.trans gap) le_rfl h.atlas.cutoffs
      let moving := ref.estimates h.atlas.cutoffs ν h.smooth (Fintype.card_fin n) hn
      let p := b.extend_poincare h.atlas.cutoffs ν hd h.smooth moving.1
      let s := b.extend_sobolev h.atlas.cutoffs ν hd h.smooth moving.2
      let c := chart b ν hd h.smooth hn pos lt
      let d := continuation b ν hd h.smooth hn pos lt spatial curveHeat est p s hq gap gain
      ∀ (_ : d.cover.StaticEstimates) (φ : X → ℝ), φ ∈ a.Test4 →
        (∀ i y, y ∈ (a.e i).source → (G.coeff i y + a.hessian φ i y).PosDef) →
        ∃ (u₀ : h.atlas.Potential) (rep : b.Represents u₀ φ), ∃ u,
          c.GlobalSolution ν (initial hd pos lt rep) u ∧
          let U := fun t x => c.ev x (h.atlas.cutoffs.inclusion β (u t))
          FormSolution h ν φ U ∧
            (a.SmoothScalar φ → UniqueClassical b ν φ U) := by
  intro h
  let := h.potential.chartMetric
  intro b hd spatial curve lunardi ref ch curveHeat est gain moving p s c d e φ reg positive
  obtain ⟨u₀,rep⟩ := h.represented (φ := φ) reg positive
  obtain ⟨u,sol,geo,full⟩ := global_of_potential ν hd h.smooth hn pos lt curveHeat est
    moving.1 moving.2 hq gap spatial gain e rep
  exact ⟨u₀,rep,u,sol,formSolution_of_geometric h ν geo,fun sm =>
    full (h.compatible.smoothScalar_iff.mpr sm)⟩

/-- The same trajectory solves the geometric problem and converges
under properness. The initial energy fixes the limit's additive constant. -/
theorem convergence_of_form :
    let h := K.locallyKahler
    let b := h.potential
    letI := b.chartMetric
    let hd := b.chartMetric_background
    ∀ (spatial : n ≠ 1 → LCMA.SpatialInputs h.atlas.ballRefinement)
      (curve : n = 1 → b.RiemannianHeat)
      (lunardi : Schauder.Lunardi (2*n) β)
      (ref : b.SobolevReference)
      (ch : b.ChenHeGlobal q)
      (_ : (ComplexCover.Form.metric b).DarvasComparison)
      (_ : (ComplexCover.Form.metric b).BermanMinimum)
      (_ : (ComplexCover.Form.metric b).BermanUniqueness),
      let curveHeat := fun h₁ => (curve h₁).existence hd.connected (by simpa using hn) h.smooth.metricRegular
      let est := lunardi.complex hn pos lt
      let gain := ((ch.rechart h.atlas.ballRechart h.smooth).estimate.localize
        h.atlas.ballRefinement.cutoffs ν).potentialEstimate ν hd.onBalls h.smooth.onBalls
        hn hq (pos.trans gap) le_rfl h.atlas.ballRefinement.cutoffs
      let moving := ref.estimates h.atlas.cutoffs ν h.smooth (Fintype.card_fin n) hn
      let p := b.extend_poincare h.atlas.cutoffs ν hd h.smooth moving.1
      let s := b.extend_sobolev h.atlas.cutoffs ν hd h.smooth moving.2
      let preserves := preserves_on_original ν hd h.smooth hn pos lt curveHeat est spatial
      let r := h.atlas.ballRechart
      let c := chart b.onBalls ν hd.onBalls h.smooth.onBalls hn pos lt
      let d := continuation b.onBalls ν hd.onBalls h.smooth.onBalls hn pos lt spatial
        (fun e => (curveHeat e).onBalls) est
        ((r.poincare_iff ν h.atlas.cutoffs r.atlas.cutoffs b).mpr p)
        ((r.sobolev_iff ν h.atlas.cutoffs r.atlas.cutoffs b n).mpr s) hq gap gain
      ∀ (_ : d.cover.StaticEstimates) (φ : X → ℝ), φ ∈ a.Test4 →
        (∀ i y, y ∈ (a.e i).source → (G.coeff i y + a.hessian φ i y).PosDef) →
        ∃ (u₀ : h.atlas.Potential) (rep : b.Represents u₀ φ), ∃ u,
          c.GlobalSolution ν (initial hd.onBalls pos lt rep.onBalls) u ∧
          let U := fun t x => c.ev x (h.atlas.ballRefinement.cutoffs.inclusion β (u t))
          FormSolution h ν φ U ∧
            (a.SmoothScalar φ → UniqueClassical b ν φ U) ∧
            (IsProper ν b preserves hd.connected →
              CscKLimitOn b ν U (b.aubinMabuchi ν u₀ φ) (startTimes a φ)) := by
  intro h
  let := h.potential.chartMetric
  intro b hd spatial curve lunardi ref ch lo minimum rigid
    curveHeat est gain moving p s preserves r c d e φ reg positive
  obtain ⟨u₀,rep⟩ := h.represented (φ := φ) reg positive
  obtain ⟨u,sol,geo,full,conv⟩ := original_convergence ν hd h.smooth hn pos lt curveHeat est
    moving.1 moving.2 hq gap spatial gain
    (lo.lower ν (by simpa using hn) h.smooth) (minimum.inClass ν (by simpa using hn))
    (rigid.inClass (by simpa using hn)) e rep
  exact ⟨u₀,rep,u,sol,formSolution_of_geometric h ν geo,fun sm =>
    full (h.compatible.smoothScalar_iff.mpr sm),
    fun proper => (conv proper).mono (fun _ hs =>
      hs.imp_right fun ⟨e,g⟩ => ⟨e,h.compatible.smoothScalar_iff.mpr g⟩)⟩

end PCF.Flow
