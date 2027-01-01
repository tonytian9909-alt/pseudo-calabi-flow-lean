module

public import Kahler.ClosedManifold
public import PCF.ShortTime.StrongProblem
public import PCF.Properness.FormProperness
public import PCF.ShortTime.ExponentialFinite

/-! # The little Hölder Cauchy problem on a compact Kähler manifold

Choose the initial exponent freely in (0,1). The auxiliary order q
only enters the global argument. Admissibility is checked on the
fixed refinement of the given manifold, in the strong space itself.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow
open Kahler MeasureTheory NormalizedChart
open scoped Manifold ContDiff

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X] {n : ℕ}
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ∞ X]
  {g : HermitianField (Fin n) X} (K : g.IsKahler) (hn : 0 < n)
  {β : ℝ} (pos : 0 < β) (lt : β < 1)

/-- The two short-time problems have a common lifespan, with only
the fixed heat and Schauder inputs on the chosen atlas. -/
theorem manifold_short_time :
    let h := K.toForm.locallyKahler
    let b := h.potential
    letI := b.chartMetric
    let c := chart b.onBalls volume b.chartMetric_background.onBalls h.smooth.onBalls hn pos lt
    b.onBalls.RiemannianHeat → Schauder.Lunardi (2*n) β →
      ∀ z ∈ c.domain, ∃ T : ℝ, 0 < T ∧ c.StableFamily volume z T ∧ c.ExponentialFamily volume z T := by
  intro h b
  let := b.chartMetric
  intro c heat sch z adm
  exact short_time_both b.onBalls volume b.chartMetric_background.onBalls h.smooth.onBalls
    hn pos lt heat sch adm

/-- For any admissible pair of orders the two solutions are fixed
before invoking properness and the static comparison theorems. -/
theorem manifold_strong_of_orders {q : ℝ} (hq : 2 * (n : ℝ) < q)
    (hgap : β < 1 - 2 * (n : ℝ) / q) :
    let h := K.toForm.locallyKahler
    let b := h.potential
    letI := b.chartMetric
    let c := chart b.onBalls volume b.chartMetric_background.onBalls h.smooth.onBalls hn pos lt
    GlobalReferences b h.smooth β q →
      ∀ z ∈ c.domain, ∃ u v, c.BothGauges volume z u v ∧
        (LimitReferences b → (ComplexCover.Form.metric b).ProperModulo → ∃ w, PairedLimit b c u v w) := by
  intro h b
  let := b.chartMetric
  intro c ref z adm
  obtain ⟨u,v,both⟩ := ref.strong_global hn b.chartMetric_background volume pos lt hq hgap z adm
  exact ⟨u,v,both,fun extra proper =>
    ref.strong_limit hn b.chartMetric_background volume pos lt hq hgap extra
      ((formProper_iff volume b).mp proper) both⟩

/-- Choose q before the references, the datum and the corresponding
trajectory. The gap is strict for every initial exponent below one. -/
theorem manifold_strong :
    ∃ q : ℝ, 2 * (n : ℝ) < q ∧ β < 1 - 2 * (n : ℝ) / q ∧
      let h := K.toForm.locallyKahler
      let b := h.potential
      letI := b.chartMetric
      let c := chart b.onBalls volume b.chartMetric_background.onBalls h.smooth.onBalls hn pos lt
      GlobalReferences b h.smooth β q →
        ∀ z ∈ c.domain, ∃ u v, c.BothGauges volume z u v ∧
          (LimitReferences b → (ComplexCover.Form.metric b).ProperModulo → ∃ w, PairedLimit b c u v w) := by
  obtain ⟨q,_,hq,hgap,_,rfl⟩ := ComplexCover.morrey_orders hn pos lt
  exact ⟨q,hq,hgap,manifold_strong_of_orders K hn pos lt hq hgap⟩

end PCF.Flow
