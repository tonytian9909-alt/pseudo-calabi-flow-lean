module

public import PCF.W1pEstimate.Evolution.DensityEvolution
public import PCF.W1pEstimate.Evolution.PressureSobolev
public import PCF.W1pEstimate.Static.PressurePatches
public import PCF.W1pEstimate.Static.PressureScale

/-! # Pressure estimates on a single family of charts

The pressure and the density evolution share the same moving atlas.
In `Tests.of_atlas` the remaining integral tests concern the potential
and the weighted forward trace only.
-/
@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.Pressure
open Kahler TimeIntegral MeasureTheory Measure Set
open scoped ComplexConjugate Topology

variable {ι E X κ V T : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace X] [MetricSpace X]
  [Fintype κ] [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
  {m t C C₁ C₂ s L : ℝ} {a : ℝ → Slice X} {b : Parameters} {k : PCF.ContinuationEstimates.Pressure.Costs}
  {ν : Measure X} {μ₀ : Measure V} {q : X → DensityChart ι E t m}
  {P u : ℝ → X → ℝ} {val : T → X → ℝ} {d : T → ℝ} {w : ℝ → ℝ}
  {σ : SmoothingScale w b.allowance}

/-- The moment coefficient and contraction cost are chosen before K.
The trace coefficient is allowed to use the selected scale. -/
structure AtlasCosts (b : Parameters) (k : Costs) (n : ℕ) (C m C₁ C₂ : ℝ)
    {w : ℝ → ℝ} (σ : SmoothingScale w b.allowance) : Prop where
  flow : DensityChart.Costs b n C m
  density : Static.Pressure.densityCost n b.p ≤ b.density
  trace : Static.Pressure.nearCost b.p b.K
    (Static.Pressure.tolerance b.K b.D + σ.W σ.r) C (max |m| C)
      ((C₁/σ.r)^2) (C₂/σ.r^2) ≤ k.trace

namespace DensityChart.OnSlice

/-- Local representatives of the smooth functions used in the static
pressure test. The representative of P is the one in the flow equation. -/
structure Probes {δ : ℝ} (h : OnSlice κ V a δ C q μ₀) (K : ℝ) (pressure : X → ℝ)
    (val : T → X → ℝ) (d : T → ℝ) (C₁ C₂ r : ℝ) where
  background : h.atlas.Background
  agrees : pressure = Static.Pressure.globalP (frame q).s (frame q).P
  lift : T → X → E → ℂ
  value : ∀ v x, (lift v x (q x).s.x).re = val v x
  realLift : ∀ v x, ∀ᶠ y in 𝓝 (q x).s.x, conj (lift v x y) = lift v x y
  compare : ∀ v, d v < 1/r → d v < 1/r^2 →
    Static.Pressure.ApproximationBounds (frame q).s (lift v) C₁ C₂ r
  tests : ∀ v, h.atlas.Tests (frame q).P ((frame q).P - lift v) K

section
open Static.Pressure CompactPatch
open scoped Manifold ContDiff

/-- Construct the same representatives used in `SmoothingScale.of_patches`
by pulling back a smooth real function along the chosen normal maps. -/
def Probes.of_patches {H Y J : Type*} [TopologicalSpace H] [ChartedSpace H X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Fintype J]
    {I : ModelWithCorners ℝ Y H} {A : J → CompactPatch I X} {L M r : ℝ}
    {δ K : ℝ} (h : OnSlice κ V a δ C q μ₀) (base : h.atlas.Background)
    (agree : P t = globalP (frame q).s (frame q).P)
    (c : ∀ x, CompactPatch.Comparison A (q x).s x L M)
    (hq : ∀ x, ContMDiffAt 𝓘(ℝ, E) I 2 (h.localMap x) (q x).s.x)
    (tr : ∀ (v : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯) x, (c x).Transforms v (pullSmooth h.localMap v x))
    (tests : ∀ v : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯, h.atlas.Tests (frame q).P
      ((frame q).P - pullSmooth h.localMap v) K) :
    let D := comparisonCost (Fintype.card ι) L M
    h.Probes K (P t) (fun v : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯ => ⇑v) (seminorm A) D (D^2) r where
  background := base
  agrees := agree
  lift := pullSmooth h.localMap
  value v x := congrArg (⇑v) (h.cutoffs.center x)
  realLift _ _ := Filter.Eventually.of_forall fun _ => Complex.conj_ofReal _
  compare v := ApproximationBounds.of_patches c hq (tr v)
  tests := tests

end

variable [BorelSpace X] [CompactSpace X] [BorelSpace V] [FiniteDimensional ℝ V]
  [IsAddHaarMeasure μ₀]

theorem Probes.mollify {h : OnSlice κ V a b.δ C q μ₀}
    (r : h.Probes b.K (P t) val d C₁ C₂ σ.r) (sm : σ.Smooths val d)
    (hk : AtlasCosts b k (Fintype.card ι) C m C₁ C₂ σ) :
    Static.Pressure.MollifiedTest (a t).μ b.p b.K b.D k.trace b.density σ.W σ.r
      (P t) (a t).Q (a t).R (a t).g := by
  have v := h.frame_represents
  rw [r.agrees, funext v.pressure, funext v.trace, funext v.gradient]
  exact Static.Pressure.mollified_of_atlas sm b.large threshold_two b.error
    (min_le_right _ _) h.cutoffs r.background (h.poisson hk.flow.nonneg)
    h.realP r.lift r.value r.realLift r.compare r.tests hk.trace hk.density

end DensityChart.OnSlice

variable [BorelSpace X] [CompactSpace X] [BorelSpace V] [FiniteDimensional ℝ V]
  [IsAddHaarMeasure μ₀] [IsFiniteMeasure ν]

/-- Produce the pressure part of the window hypotheses directly from
the local equations and the geometry of the moving charts. -/
theorem Tests.of_atlas
    (hk : AtlasCosts b k (Fintype.card ι) C m C₁ C₂ σ) (sm : σ.Smooths val d)
    (win : Potential.Window (fun t => (a t).μ) u s L b.order b.V)
    (comp : ∀ t ∈ Ioo s (s+L), ∀ x, (a t).R x ≤ k.M * (u t x ^ b.n + 1))
    (pot : PotentialInput b k σ.W σ.r s L a P u)
    (family : Family ν (fun r => (a r).μ) (fun r => (a r).u b.δ)
      (fun r => (a r).F) (Ico s (s+L)))
    (cu : ContinuousOn (Function.uncurry (speed (fun r => (a r).u b.δ)))
      (Ioo s (s+L) ×ˢ univ))
    (cf : ContinuousOn (Function.uncurry (speed (fun r => (a r).F)))
      (Ioo s (s+L) ×ˢ univ))
    (hf : ∀ t ∈ Ioo s (s+L), ∀ x, |(a t).F x| ≤ b.B)
    (charts : ∀ t ∈ Ioo s (s+L), ∃ q : X → DensityChart ι E t m,
      ∃ h : DensityChart.OnSlice κ V a b.δ C q μ₀, Nonempty (h.Probes b.K (P t) val d C₁ C₂ σ.r)) :
    Tests b k σ.W σ.r s L a P u := by
  have hc : ∀ t ∈ Ioo s (s+L), ∃ q : X → DensityChart ι E t m,
      Nonempty (DensityChart.OnSlice κ V a b.δ C q μ₀) := by
    intro t ht
    obtain ⟨q, h, _⟩ := charts t ht
    exact ⟨q, ⟨h⟩⟩
  obtain ⟨time, flow⟩ := DensityChart.time_and_flow hk.flow family cu cf hf hc
  refine ⟨win, comp, pot, ?_, ?_, time, flow⟩
  · intro t ht
    obtain ⟨q, h, ⟨r⟩⟩ := charts t ht
    rw [r.agrees]
    exact h.cutoffs.continuous (fun i => (h.tests.hp i).continuousOn)
  · intro t ht
    obtain ⟨q, h, ⟨r⟩⟩ := charts t ht
    exact r.mollify sm hk

end PCF.ContinuationEstimates.Pressure
