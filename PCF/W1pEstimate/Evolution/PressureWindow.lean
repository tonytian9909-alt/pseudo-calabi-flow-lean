module

public import Kahler.ReferencePatch
public import PCF.W1pEstimate.Evolution.PotentialScalars

/-! # Pressure tests in two coordinate systems

Theorem 4.3 from the two atlases.

The time-dependent additive constant in the velocity may differ from
the normalization of the pressure used in the density test. Shift the
continuous approximant by the same number before smoothing. Neither
the modulus nor the costs change.
-/
@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.Pressure.Geometry.Order
open Kahler MeasureTheory Measure Potential Static.Potential Set
open scoped Topology

variable {n : ℕ} {g : Geometry n} {w : ℝ → ℝ}
  {κ κ' X E V T : Type*} [Fintype κ] [Fintype κ']
  [MetricSpace X] [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
  {t s L : ℝ} {ω : Measure V} {ν : Measure X} {o : g.Order}
  {σ : SmoothingScale w o.parameters.allowance} {a : ℝ → Slice X}
  {P u v : ℝ → X → ℝ} {val : T → X → ℝ} {d : T → ℝ}

/-- The background-normal atlas at one interior time. The local source
is P minus a spatial constant. No Green identity, continuity of
contractions or differentiated moment is part of this structure. -/
structure ReferenceData (o : g.Order) (σ : SmoothingScale w o.parameters.allowance)
    (a : ℝ → Slice X) (P u v : ℝ → X → ℝ) (val : T → X → ℝ)
    (κ E : Type*) [Fintype κ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ω : Measure V) (t : ℝ) where
  q : X → TimeChart n E t g.R₀
  atlas : PotentialAtlas κ (a t).μ ω (fun x => (q x).s)
  localMap : X → E → X
  cut : atlas.Cutoffs localMap
  volume : (a t).μ.real univ ≤ g.V
  trace : ∀ x, (a t).R x = 1 + Wedge.trace (q x).s.w
  offset : ℝ
  agrees : ∀ x, ((q x).P (q x).s.x).re = P t x - offset
  potential : ∀ x, |Forward.Fields.φ q x| ≤ g.b.A
  pressure : ∀ x, |((q x).P (q x).s.x).re| ≤ g.P₀
  ricci : ∀ x i, |((q x).s.ricci (q x).s.g₀ i i).re| ≤ g.b.ric
  curvature : ∀ x, (q x).s.curvatureLower g.b.R
  log : ∀ x, (fun j => (a j).F x) =ᶠ[𝓝 t] (q x).log
  grad : ∀ x, (fun j => v j x) =ᶠ[𝓝 t] (q x).curve.test g.b 2
  lap : ∀ x, (fun j => u j x) =ᶠ[𝓝 t] Forward.test (q x).s (o.lam σ) (q x).u
  lift : T → X → E → ℂ
  value : ∀ f x, (lift f x (q x).s.x).re = val f x
  scalars : ∀ f, Scalars o σ q atlas (u t) (v t) (lift f)

/-- The one remaining bound concerns the background gradient of the
smooth approximation. It does not involve the moving trace. -/
structure ReferenceSlice (o : g.Order) (σ : SmoothingScale w o.parameters.allowance)
    (a : ℝ → Slice X) (P u v : ℝ → X → ℝ) (val : T → X → ℝ) (d : T → ℝ)
    (κ E : Type*) [Fintype κ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ω : Measure V) (t : ℝ) extends ReferenceData o σ a P u v val κ E ω t where
  compare : ∀ f, d f < 1/σ.r → d f < 1/σ.r^2 → ∀ x,
    ((q x).s.normSq (lift f x) (q x).s.x).re ≤ (g.C₁/σ.r)^2

open scoped Manifold ContDiff in
/-- Reuse the differential transformation already needed for the Green
tests. Only the first half of the seminorm budget is used here. -/
def ReferenceSlice.of_patches {μ₀ : Measure V} {H : Type*} [TopologicalSpace H] [ChartedSpace H X]
    {I : ModelWithCorners ℝ V H} {A : κ → CompactPatch I X} {M : ℝ}
    (h : ReferenceData o σ a P u v (fun f : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯ => ⇑f) κ E μ₀ t)
    (c : CompactPatch.Reference A h.atlas L M)
    (cost : g.C₁ = CompactPatch.comparisonCost n L M) :
    ReferenceSlice o σ a P u v (fun f : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯ => ⇑f)
      (CompactPatch.seminorm A) κ E μ₀ t where
  toReferenceData := h
  compare f h₁ _ x := by
    have hval : ChartGreen.val (fun x => (h.q x).s) (h.lift f) = ⇑f := funext (h.value f)
    have ht := (h.scalars f).approx
    rw [hval] at ht
    rw [cost]
    simpa only [Fintype.card_fin] using c.gradient ht h₁ x

variable [BorelSpace X] [CompactSpace X] [BorelSpace V] [FiniteDimensional ℝ V]
  [IsAddHaarMeasure ω]

theorem ReferenceSlice.tests (h : ReferenceSlice o σ a P u v val d κ E ω t)
    (sm : σ.Smooths val d) (hf : ∀ x, |(a t).F x| ≤ g.b.B)
    (near : Near σ.W o.parameters.allowance (P t)) :
    Nonempty (PotentialSlice o σ a P u v E t) := by
  have := (a t).finite
  obtain ⟨f, _, modf, err⟩ := near.sub_const h.offset
  obtain ⟨z, _, _, hz, h₁, h₂⟩ := sm.from_approximant modf err
  have he (x) : |Forward.Fields.e h.q (h.lift z) x| ≤ o.error σ := by
    rw [Forward.Fields.e, h.agrees, h.value]
    exact (hz x).le
  have hd (x) : |Forward.Fields.F h.q x| ≤ g.b.B := by
    have hF : (a t).F x = (h.q x).log t := (h.log x).self_of_nhds
    have ht := hf x
    rw [hF, TimeChart.log, NormalPair.logRatio, (h.q x).at_u] at ht
    exact ht
  have b := h.scalars z
  obtain ⟨green, logGreen, flux⟩ := b.gradient_fluxes h.cut
  exact ⟨⟨h.q, h.lift z, h.offset, h.agrees, h.trace,
    ⟨h.grad, h.log, rfl, h.potential, hd, h.pressure, h.ricci, h.curvature, b.diffZ,
      he, h.compare z h₁ h₂, b.gradient_regular h.cut, green, logGreen, flux⟩,
    ⟨h.volume, h.lap, h.log, h.potential, hd, h.pressure, h.ricci, h.curvature, he,
      h.compare z h₁ h₂, b.forward_regular h.cut, b.forward_fluxes h.cut⟩⟩⟩

variable [IsFiniteMeasure ν]

/-- Only geometric data on open slices and joint regularity of the
time observables remain. The same P occurs in the two normal frames. -/
structure Charts (o : g.Order) (σ : SmoothingScale w o.parameters.allowance)
    (a : ℝ → Slice X) (P u v : ℝ → X → ℝ) (val : T → X → ℝ) (d : T → ℝ)
    (κ κ' E : Type*) [Fintype κ] [Fintype κ'] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ω : Measure V) (ν : Measure X) (s L : ℝ) : Prop where
  time : RegularWindow o ν a u v s L
  reference : ∀ j ∈ Ioo s (s+L), Nonempty (ReferenceSlice o σ a P u v val d κ E ω j)
  moving : ∀ j ∈ Ioo s (s+L), ∃ q : X → DensityChart (Fin n) E j g.R₀,
    ∃ h : DensityChart.OnSlice κ' V a o.δ g.b.ric q ω,
      Nonempty (h.Probes o.parameters.K (P j) val d g.C₁ g.C₂ σ.r)

theorem Charts.tests (h : Charts o σ a P u v val d κ κ' E ω ν s L)
    (sm : σ.Smooths val d) (hf : ∀ j ∈ Ioo s (s+L), ∀ x, |(a j).F x| ≤ g.b.B)
    (near : ∀ j ∈ Ioo s (s+L), Near σ.W o.parameters.allowance (P j)) :
    Tests o.parameters (o.costs σ) σ.W σ.r s L a P u := by
  have tests (j) (hj : j ∈ Ioo s (s+L)) :=
    (Classical.choice (h.reference j hj)).tests sm (hf j hj) (near j hj)
  obtain ⟨win, comp, pot⟩ := h.time.potential tests
  have hk : AtlasCosts o.parameters (o.costs σ) (Fintype.card (Fin n)) g.b.ric g.R₀
      g.C₁ g.C₂ σ := by rw [Fintype.card_fin]; exact o.atlas_costs σ
  exact Tests.of_atlas hk sm win comp pot h.time.family h.time.density h.time.dF hf h.moving

/-- Finite Sobolev estimate on a translated window. The original
modulus can be used in the hypothesis even when smoothing enlarged it. -/
theorem Charts.sobolev (h : Charts o σ a P u v val d κ κ' E ω ν s L)
    (sm : σ.Smooths val d) (hf : ∀ j ∈ Ioo s (s+L), ∀ x, |(a j).F x| ≤ g.b.B)
    (near : ∀ j ∈ Ioo s (s+L), Near w o.parameters.allowance (P j))
    {ε q : ℝ} (he : 0 < ε) (hq : 0 < q) (hp : q ≤ 2*o.p)
    (ht : t ∈ Ico (s+ε) (s+L)) {G : X → ℝ}
    (cg : Continuous G) (hg : ∀ x, 0 ≤ G x) (eq : (a t).g = fun x => G x ^ 2) :
    Kahler.sobolev (a t).μ q (a t).F G ≤
      (o.costs σ).interior o.parameters σ.W σ.r L ε q := by
  have hn (j) (hj : j ∈ Ioo s (s+L)) := σ.near (near j hj)
  exact (h.tests sm hf hn).sobolev σ.mod σ.pos σ.small hf hn he hq hp t ht cg hg eq

end PCF.ContinuationEstimates.Pressure.Geometry.Order
