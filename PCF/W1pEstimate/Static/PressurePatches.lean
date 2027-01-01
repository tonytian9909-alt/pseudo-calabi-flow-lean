module

public import Kahler.PatchComparison
public import PCF.W1pEstimate.Static.PressureFields

/-! # From the compact patch seminorm to the moving pressure bounds -/

@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.Static.Pressure
open Kahler CompactPatch
open scoped Manifold ContDiff ComplexConjugate

variable {ι E V H X κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace H] [MetricSpace X] [ChartedSpace H X] {I : ModelWithCorners ℝ V H}
  {A : κ → CompactPatch I X} {s : X → NormalPair ι E} {q : X → E → X} {L M r : ℝ}

def pullSmooth (q : X → E → X) (f : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯) (x : X) (y : E) : ℂ := f (q x y)

/-- Only the constants of the fixed compact patches and reference
metric enter C₁. C₂ is its square. -/
theorem ApproximationBounds.of_patches
    (c : ∀ x, CompactPatch.Comparison A (s x) x L M)
    (hq : ∀ x, ContMDiffAt 𝓘(ℝ, E) I 2 (q x) (s x).x)
    {f : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯}
    (tr : ∀ x, (c x).Transforms f (pullSmooth q f x))
    (h₁ : seminorm A f < 1/r) (h₂ : seminorm A f < 1/r^2) :
    let C := comparisonCost (Fintype.card ι) L M
    ApproximationBounds s (pullSmooth q f) C (C ^ 2) r := by
  refine ⟨?_, fun x => (c x).bounds (tr x) h₁ h₂⟩
  intro x
  have h : ContDiffAt ℝ 2 (f ∘ q x) (s x).x :=
    ((f.contMDiff.contMDiffAt.of_le (by simp)).comp _ (hq x)).contDiffAt
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp _ h

end PCF.ContinuationEstimates.Static.Pressure
