module

public import Kahler.ProductGeometry.ProductPullback
public import Kahler.ProductGeometry.ProductLaplacianChart

/-! # Volume and subharmonicity for the metric on the product tangent bundle

Both predicates use the pullback by the manifold derivative of the
parametrization. The block formulas only enter their proofs.
-/
@[expose] public section
noncomputable section
namespace Kahler

open Set MeasureTheory MatrixCalculus

theorem chartMeasure_congr {E M : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    (ν : Measure E) (e : OpenPartialHomeomorph E M) {f g : E → ℝ}
    (h : EqOn f g e.source) : chartMeasure ν e f = chartMeasure ν e g := by
  ext s hs
  rw [chartMeasure_apply _ _ _ hs, chartMeasure_apply _ _ _ hs]
  exact setLIntegral_congr_fun (chart_preimage_measurable e hs)
    (fun _ hx => congrArg ENNReal.ofReal (h hx.1))

namespace ComplexCover.Potential
variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} (k : a.Potential) {l : ℝ}
local notation "E" => (ι → ℂ)

def productPullbackDensity (hl : 0 < l) (i : κ) (p : E × ℝ) : ℝ :=
  Real.sqrt (productGram (k.productPullbackMetric hl i p)).det

/-- Test the divergence in every chart containing the point. -/
def ProductSubharmonicOn (hl : 0 < l) (S : Set (M × ℝ)) (V : M × ℝ → ℝ) : Prop :=
  ∀ (i : κ) (y : E) (s : ℝ), y ∈ (a.e i).source → (a.e i y,s) ∈ S →
    0 ≤ coordinateLaplacian (k.productPullbackMetric hl i) (k.productPullbackDensity hl i)
      (fun z => V (a.e i z.1,z.2)) (y,s)

theorem productLaplacian_pullback (hl : 0 < l) {V : M × ℝ → ℝ} {S : Set (M × ℝ)}
    (reg : a.TwiceProductOn S V) {i : κ} {y : E} {s : ℝ}
    (hi : y ∈ (a.e i).source) (hs : (a.e i y,s) ∈ S) :
    k.productLaplacian l V (a.e i y,s) =
      coordinateLaplacian (k.productPullbackMetric hl i) (k.productPullbackDensity hl i)
        (fun z => V (a.e i z.1,z.2)) (y,s) := by
  rw [k.productLaplacian_chart hl reg hi hs]
  have hb := k.productPullbackMetric_eventually hl (p := (y,s)) hi
  exact (coordinateLaplacian_congr _ _ _ hb
    (hb.mono fun p eq => congrArg (fun B => Real.sqrt (productGram B).det) eq)
    Filter.EventuallyEq.rfl).symm

theorem productSubharmonicOn_iff (hl : 0 < l) {V : M × ℝ → ℝ} {S : Set (M × ℝ)}
    (reg : a.TwiceProductOn S V) :
    k.ProductSubharmonicOn hl S V ↔ ∀ p ∈ S, 0 ≤ k.productLaplacian l V p := by
  constructor
  · rintro h ⟨x,s⟩ hs
    have mem : (a.e (a.index x) (a.point x),s) ∈ S := by rwa [a.point_eq]
    have eq := k.productLaplacian_pullback hl reg (a.point_mem x) mem
    rw [a.point_eq] at eq
    exact le_trans (h _ _ _ (a.point_mem x) mem) eq.symm.le
  intro h i y s hi hs
  rw [← k.productLaplacian_pullback hl reg hi hs]
  exact h _ hs

variable [MeasurableSpace M] [BorelSpace M]

def IsProductVolume (hl : 0 < l) (μ : Measure (M × ℝ)) : Prop :=
  ∀ i, μ.restrict ((a.e i).prod (OpenPartialHomeomorph.refl ℝ)).target =
    chartMeasure (MeasureTheory.volume.prod (MeasureTheory.volume : Measure ℝ))
      ((a.e i).prod (OpenPartialHomeomorph.refl ℝ))
      (k.productPullbackDensity hl i)

theorem productVolume_isProductVolume [Countable κ] (hl : 0 < l) :
    k.IsProductVolume hl (k.productVolume l) := by
  intro i
  rw [k.productVolume_chart]
  refine chartMeasure_congr _ _ (fun p hp => ?_)
  rw [productPullbackDensity, k.productPullbackMetric_eq hl hp.1]
  rfl

end ComplexCover.Potential
end Kahler
