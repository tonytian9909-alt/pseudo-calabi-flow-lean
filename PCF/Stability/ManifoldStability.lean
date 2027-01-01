module

public import Kahler.ClosedManifold
public import Kahler.FormConstantScalar
public import PCF.Stability.NormalizedStability
public import PCF.Flow.BackgroundProblem
import Mathlib.Tactic.NormNum

/-! # Chen–Zheng stability from a fixed cscK background

Use the same finite refinement and references as for existence.
The positive-dimensional case includes
manifolds with nontrivial holomorphic vector fields.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow
open Kahler MeasureTheory NormalizedChart

namespace GlobalReferences
variable {X κ : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] {n : ℕ} {a : ComplexCover (Fin n) κ X}
  {b : a.Potential} {hb : b.Smooth} {β q : ℝ} (ref : GlobalReferences b hb β q)
  (hn : 0 < n) (hd : b.BackgroundDistance)
  (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]
  (pos : 0 < β) (lt : β < 1) (hq : 2 * (n : ℝ) < q) (hgap : β < 1 - 2 * (n : ℝ) / q)
include ref hq hgap

theorem stability_at (l : State b ν) (crit : ((family b ν).u l).ConstantScalar) :
    let c := chart b.onBalls ν hd.onBalls hb.onBalls hn pos lt
    StableAt b ν c (c.coord (rechartState ν a.ballRechart b l)) := by
  exact stable_at ν hd hb hn pos lt l crit (ref.data hn hd ν pos lt hq hgap)
    (ref.estimates hn hd ν pos lt hq hgap)

/-- In a cscK background the strong radius is measured from zero. -/
theorem stability (crit : b.ConstantScalar) :
    StableAt b ν (chart b.onBalls ν hd.onBalls hb.onBalls hn pos lt) 0 := by
  have h := ref.stability_at hn hd ν pos lt hq hgap (origin b ν) (origin_constantScalar b ν crit)
  let c := chart b.onBalls ν hd.onBalls hb.onBalls hn pos lt
  have eq : c.coord (rechartState ν a.ballRechart b (origin b ν)) = 0 :=
    c.coord_eq_zero (h := rechartState ν a.ballRechart b (origin b ν)) rfl
  exact eq ▸ h

end GlobalReferences

open scoped Manifold ContDiff Matrix.Norms.Operator ComplexOrder

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X] {n : ℕ}
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ∞ X]
  {g : HermitianField (Fin n) X}

/-- The reference curvature condition is on the input metric. The
solution accepts little Hölder data, including data of nonzero energy. -/
theorem manifold_stability_of_orders (K : g.IsKahler) (hn : 0 < n)
    {β q : ℝ} (pos : 0 < β) (lt : β < 1) (hq : 2 * (n : ℝ) < q)
    (hgap : β < 1 - 2 * (n : ℝ) / q)
    (crit : g.toForm.ConstantScalar) :
    let h := K.toForm.locallyKahler
    let b := h.potential
    letI := b.chartMetric
    GlobalReferences b h.smooth β q →
      StableAt b volume (chart b.onBalls volume b.chartMetric_background.onBalls
        h.smooth.onBalls hn pos lt) 0 := by
  intro h b
  let := b.chartMetric
  intro ref
  apply ref.stability hn b.chartMetric_background volume pos lt hq hgap
  exact (h.constantScalar_iff h (u := h.potential) (fun _ _ hy => h.metric hy)).mp crit

/-- The default order pair used by the smooth metric problem. -/
theorem manifold_stability (K : g.IsKahler) (hn : 0 < n)
    (crit : g.toForm.ConstantScalar) :
    let h := K.toForm.locallyKahler
    let b := h.potential
    letI := b.chartMetric
    GlobalReferences b h.smooth →
      StableAt b volume (chart b.onBalls volume b.chartMetric_background.onBalls
        h.smooth.onBalls hn (β := 1/4) (by norm_num) (by norm_num)) 0 := by
  exact manifold_stability_of_orders K hn (β := 1/4) (by norm_num) (by norm_num)
    (GlobalReferences.exponents hn).1 (GlobalReferences.gap hn) crit

end PCF.Flow
