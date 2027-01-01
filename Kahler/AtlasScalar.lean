module

public import Kahler.PotentialCutoff

/-! # Scalar representatives in fixed and pointwise charts

A C² scalar supplies its own Hessian and differential transformations.
Combining two such scalars gives a test for any cofactor density.
-/
@[expose] public section
noncomputable section
namespace Kahler.PotentialAtlas
open MeasureTheory
variable {ι κ M E V : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [MeasurableSpace M] [TopologicalSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
  {μ : Measure M} {ν : Measure V} {s : M → NormalPair ι E}
  {f u : M → ℝ} {F U : M → E → ℂ}
  {a : PotentialAtlas κ μ ν s} {q : M → E → M}

structure Scalar (a : PotentialAtlas κ μ ν s) (f : M → ℝ) (F : M → E → ℂ) : Prop where
  smooth : ∀ i, ContDiffOn ℝ 2 (f ∘ (a.chart i).param) (a.chart i).U
  change : ∀ i, (a.chart i).Transforms f f F F

namespace Scalar

theorem transforms (hf : a.Scalar f F) (hu : a.Scalar u U) (i : κ) :
    (a.chart i).Transforms f u F U :=
  fun y hy => ⟨(hf.change i y hy).hessian, (hu.change i y hy).du, (hf.change i y hy).df⟩

theorem test (hf : a.Scalar f F) (hu : a.Scalar u U) (cut : a.Cutoffs q) (k : CofactorKind) :
    a.Test k f u F U :=
  cut.test k hf.smooth (hf.transforms hu)

theorem continuous (hf : a.Scalar f F) (cut : a.Cutoffs q) : Continuous f :=
  a.continuous_of_sections cut.sections fun i => (hf.smooth i).continuousOn

end Scalar
end Kahler.PotentialAtlas
