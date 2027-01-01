module

public import Kahler.ModelMetric
public import PCF.Continuation.RicciContinuation
public import PCF.Flow.CurveTheorems
public import PCF.Equation.MixedEnergy
public import PCF.Flow.OriginalEnergy

/-! # Long-time existence and convergence of the pseudo-Calabi flow

Import this file for the smooth tangent-bundle theorem and both versions
with the literature inputs spelled out. The curve case is
`PCF.Flow.manifold_curve_global_and_limit`. In higher dimension each
spatial input below is on the same ball refinement and precedes the
choice of a flow. Only the final implication uses properness.
-/
@[expose] public section
namespace PCF.Flow
open Kahler MeasureTheory
open scoped Manifold ContDiff

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X] {n : ℕ}
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ∞ X]
  {g g₀ : HermitianField (Fin n) X}

/-- Tian–Zheng, Theorems 6.5 and 6.6, for n ≥ 2. The spatial Sobolev
gain is fixed at 1 + 1/(2n) and the Chen–He exponent at 4n. The two
Yau premises are the auxiliary equation and the signed penalty equations.
All convergence conclusions concern the flow already constructed. -/
theorem manifold_higher_global_and_limit (K : g.IsKahler) (L : g₀.IsKahler)
    (same : Nonempty (g₀.toForm.diff g.toForm).DeRhamPrimitive) (hn : 2 ≤ n) :
    let h := K.toForm.locallyKahler
    let b := h.potential
    letI := b.chartMetric
    let A := h.atlas.ballRefinement
    A.BallReference →
    (∀ k : A.Potential, k.RiemannianHeat) →
    A.LiYauReference →
    DemaillyC2 (Fin n) → A.LiSchoen →
    Schauder.Lunardi (2*n) (1/4) →
    b.unitWedge.NashSobolevAt (2*n) (nashGain n) →
    b.ChenHeReference (4*n) →
    (ComplexCover.Form.metric b.onBalls).YauEquation →
    (∀ i, (ComplexCover.Form.metric (b.onBalls.ricciBackground h.smooth.onBalls i)).YauEquation) →
    ∃ m U, TangentFlow K volume g₀ m U ∧
      (g.toForm.unitWedge.DarvasPathBound →
        g.toForm.BermanMinimum →
        g.toForm.BermanUniqueness →
        g.toForm.ProperModulo →
          ∃ gLim ψ, TangentLimit K volume m U gLim ψ) := by
  intro h b
  let := b.chartMetric
  intro A balls heat harnack dbar mean schauder sobolev chenHe aux penalty
  have ref : GlobalReferences b h.smooth :=
    (GlobalReferences.higher_iff hn).mpr
      ⟨⟨balls,⟨heat,harnack⟩,dbar,mean⟩,schauder,sobolev,chenHe,aux,penalty⟩
  obtain ⟨m,U,flow,lim⟩ := manifold_global_and_limit K L same (by omega) ref
  exact ⟨m,U,flow,fun dist minimum rigid => lim ⟨dist,minimum,rigid⟩⟩

/-- The same result with the auxiliary and the two signed equations
specified by real exterior powers and the projected differential. -/
theorem manifold_higher_of_volume (K : g.IsKahler) (L : g₀.IsKahler)
    (same : Nonempty (g₀.toForm.diff g.toForm).DeRhamPrimitive) (hn : 2 ≤ n) :
    let h := K.toForm.locallyKahler
    let b := h.potential
    letI := b.chartMetric
    let A := h.atlas.ballRefinement
    A.BallReference →
    (∀ k : A.Potential, k.RiemannianHeat) →
    A.LiYauReference →
    DemaillyC2 (Fin n) → A.LiSchoen →
    Schauder.Lunardi (2*n) (1/4) →
    b.unitWedge.NashSobolevAt (2*n) (nashGain n) →
    b.ChenHeReference (4*n) →
    (ComplexCover.Form.metric b.onBalls).PositiveSlopeVolume →
    (∀ i, (ComplexCover.Form.metric (b.onBalls.ricciBackground h.smooth.onBalls i)).PositiveSlopeVolume) →
    ∃ m U, TangentFlow K volume g₀ m U ∧
      (g.toForm.unitWedge.DarvasPathBound →
        g.toForm.BermanMinimum →
        g.toForm.BermanUniqueness →
        g.toForm.ProperModulo →
          ∃ gLim ψ, TangentLimit K volume m U gLim ψ) := by
  intro h b
  let := b.chartMetric
  intro A balls heat harnack dbar mean schauder sobolev chenHe aux penalty
  exact manifold_higher_global_and_limit K L same hn balls heat harnack dbar mean schauder
    sobolev chenHe (ComplexCover.Form.positiveSlopeVolume_iff_yauEquation.mp aux)
    (fun i => ComplexCover.Form.positiveSlopeVolume_iff_yauEquation.mp (penalty i))

/-- Equation (6.4) for the actual time derivative of the potential,
including the right derivative at zero. The slice is the one representing
the tangent metric. The energy and the mean of the velocity use the same
representative and the same probability volume. -/
theorem TangentFlow.curvatureAt {K : g.IsKahler} {ν : Measure (Fin n → ℂ)}
    [ν.IsAddHaarMeasure] {m : ℝ → HermitianField (Fin n) X} {U : ℝ → X → ℝ}
    (flow : TangentFlow K ν g₀ m U) {t : ℝ} (ht : 0 ≤ t) :
    let b := K.toForm.locallyKahler.potential
    letI := b.chartMetric
    let v := fun x => derivWithin (fun s => U s x) (Set.Ici 0) t
    ∃ u, CurvatureAt b ν U t (Set.Ici 0) u v ∧
      (∫ x, v x ∂u.probability ν) = 0 ∧ b.aubinMabuchi ν u (U t) = 0 := by
  intro b
  let := b.chartMetric
  intro v
  have pressure : PressureFlowAt b ν U t (Set.Ici 0) := (flow.pressure t ht).exists
  obtain ⟨u,w,eq,mean⟩ :=
    ScalarFlowAt.iff_curvature.mp (ScalarFlowAt.iff_pressure.mpr pressure)
  have same : v = w := funext fun x =>
    (eq.velocity x).derivWithin (uniqueDiffOn_Ici 0 t ht)
  rw [same]
  exact ⟨u,eq,mean,flow.normalized t ht u eq.represented⟩

end PCF.Flow

namespace PCF.Flow
open Kahler MeasureTheory
open scoped Manifold ContDiff

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (Fin 1 → ℂ) X] [IsManifold 𝓘(ℂ, Fin 1 → ℂ) ∞ X]
  {g g₀ : HermitianField (Fin 1) X}

/-- On a curve the real volume equation is used on the two signed
backgrounds alone. -/
theorem manifold_curve_of_volume (K : g.IsKahler) (L : g₀.IsKahler)
    (same : Nonempty (g₀.toForm.diff g.toForm).DeRhamPrimitive) :
    let h := K.toForm.locallyKahler
    let b := h.potential
    letI := b.chartMetric
    b.RiemannianHeat → Schauder.Lunardi 2 (1/4) → Schauder.Lunardi 2 (1/2) →
    (∀ i, (ComplexCover.Form.metric (b.onBalls.ricciBackground h.smooth.onBalls i)).PositiveSlopeVolume) →
    ∃ m U, TangentFlow K volume g₀ m U ∧
      (g.toForm.unitWedge.DarvasPathBound →
        g.toForm.BermanMinimum →
        g.toForm.BermanUniqueness →
        g.toForm.ProperModulo →
          ∃ gLim ψ, TangentLimit K volume m U gLim ψ) := by
  intro h b
  let := b.chartMetric
  intro heat lower upper penalty
  exact manifold_curve_global_and_limit K L same heat lower upper
    (fun i => ComplexCover.Form.positiveSlopeVolume_iff_yauEquation.mp (penalty i))

end PCF.Flow
