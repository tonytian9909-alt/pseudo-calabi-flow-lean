module

public import PCF.W1pEstimate.Evolution.PressureWindow
public import PCF.W1pEstimate.WeightedGradient
public import PCF.W1pEstimate.Static.MetricAtlas

/-! # From local geometric data to the two estimates of §4

One geometric family is fixed before the choice of the pressure modulus.
The manifold partition is used only to smooth a continuous approximant.
-/
@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates
open MeasureTheory Measure Set Kahler
open scoped Manifold ContDiff

variable {H X E V κ κ' T : Type*} [MeasurableSpace X] [MetricSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [MeasurableSpace V] [Fintype κ] [Fintype κ']
  {d : Equation H X} {slice : H → Pressure.Slice X}
  {ν : Measure X} {μ₀ : Measure V} {g : Pressure.Geometry d.n}
  {o : g.Order} {w : ℝ → ℝ} {σ : SmoothingScale w o.parameters.allowance}
  {val : T → X → ℝ} {D : T → ℝ}

/-- Geometric data needed on translates of a half-open window. The two
weighted tests u and v may be chosen separately on each window. -/
def ChartWindows (d : Equation H X) (slice : H → Pressure.Slice X)
    {g : Pressure.Geometry d.n} (o : g.Order) (σ : SmoothingScale w o.parameters.allowance)
    (val : T → X → ℝ) (D : T → ℝ) (κ κ' E : Type*) [Fintype κ] [Fintype κ']
    [NormedAddCommGroup E] [NormedSpace ℝ E] (μ₀ : Measure V) (ν : Measure X) : Prop :=
  ∀ L : ℝ, 0 < L → ∀ φ I, d.solution φ I → ∀ s, Ico s (s+L) ⊆ interior I →
    (∀ t ∈ Ico s (s+L), ∀ x, |d.F (φ t) x| ≤ g.b.B) →
    (∀ t ∈ Ico s (s+L), Near σ.W o.parameters.allowance (d.P (φ t))) →
    ∃ u v, o.Charts σ (slice ∘ φ) (d.P ∘ φ) u v val D κ κ' E μ₀ ν s L

variable [BorelSpace X] [CompactSpace X] [IsFiniteMeasure ν] [BorelSpace V]
  [FiniteDimensional ℝ V] [IsAddHaarMeasure μ₀]

theorem WindowTests.of_charts
    (density : ∀ h, (slice h).F = d.F h)
    (sm : σ.Smooths val D) (h : ChartWindows d slice o σ val D κ κ' E μ₀ ν) :
    WindowTests d slice o.parameters σ.W σ.r := by
  intro L hL
  refine ⟨o.costs σ, ?_⟩
  intro φ I sol s sub hf near
  obtain ⟨u, v, data⟩ := h L hL φ I sol s sub hf near
  refine ⟨u, data.tests sm ?_ (fun t ht => near t (Ioo_subset_Ico_self ht))⟩
  intro t ht x
  rw [Function.comp_apply, density]
  exact hf t (Ioo_subset_Ico_self ht) x

variable {a : Norms H d.n}

/-- It suffices to realize charts at one order for each density bound
and one smoothing scale for each modulus. -/
def TestedFamily.of_selected_charts (slice : H → Pressure.Slice X)
    (density : ∀ h, (slice h).F = d.F h)
    (norm : ∀ h, a.grad a.p h ^ a.p = moment (slice h).μ (a.p/2) (slice h).g)
    (geometry : ∀ B : ℝ, 0 ≤ B → ∃ g : Pressure.Geometry d.n, g.b.B = B ∧
      ∃ o : g.Order, a.p ≤ 2*o.p ∧ ∀ w : ℝ → ℝ, Modulus w →
        ∃ σ : SmoothingScale w o.parameters.allowance, σ.Smooths val D ∧
          ChartWindows d slice o σ val D κ κ' E μ₀ ν) : TestedFamily d a where
  slice := slice
  density := density
  norm := norm
  tests := by
    intro B hb
    obtain ⟨g, hg, o, hp, charts⟩ := geometry B hb
    refine ⟨o.parameters, hg, rfl, hp, ?_⟩
    intro w hw
    obtain ⟨σ, sm, test⟩ := charts w hw
    exact ⟨σ, WindowTests.of_charts density sm test⟩

variable {Y J G : Type*} [Fintype J] [TopologicalSpace G]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [ChartedSpace G X]
  {I : ModelWithCorners ℝ Y G} [IsManifold I ∞ X]

/-- The target exponent is fixed before B. Given B, choose the two
moment orders and the allowance before looking at the modulus. A single
partition scale works for every translate and every solution. -/
def TestedFamily.of_charts (slice : H → Pressure.Slice X)
    (density : ∀ h, (slice h).F = d.F h)
    (norm : ∀ h, a.grad a.p h ^ a.p = moment (slice h).μ (a.p/2) (slice h).g)
    (A : J → CompactPatch I X)
    (geometry : ∀ B : ℝ, 0 ≤ B → ∃ g : Pressure.Geometry d.n, g.b.B = B ∧
      ∀ o : g.Order, a.p ≤ 2*o.p → ∀ w : ℝ → ℝ, Modulus w →
        ∀ σ : SmoothingScale w o.parameters.allowance, σ.r < 1 →
        σ.W σ.r = o.parameters.allowance →
        ChartWindows d slice o σ (fun f : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯ => ⇑f)
          (CompactPatch.seminorm A) κ κ' E μ₀ ν) :
    TestedFamily d a := by
  refine .of_selected_charts (val := fun f : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯ => ⇑f)
    (D := CompactPatch.seminorm A) (κ := κ) (κ' := κ') (E := E) (μ₀ := μ₀) (ν := ν)
    slice density norm ?_
  intro B hb
  obtain ⟨g, hg, charts⟩ := geometry B hb
  obtain ⟨o, hp⟩ := g.exists_order a.p
  refine ⟨g, hg, o, hp, ?_⟩
  intro w hw
  obtain ⟨σ, hr, eq, sm⟩ :=
    SmoothingScale.of_patches A o.parameters.allowance_pos zero_lt_one hw
  exact ⟨σ, sm, charts o hp w hw σ hr eq⟩

end PCF.ContinuationEstimates
