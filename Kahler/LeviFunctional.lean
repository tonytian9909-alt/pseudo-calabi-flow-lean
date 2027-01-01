module

public import Kahler.Pluripotential.WeakLeviParts
public import Mathlib.Analysis.Distribution.TestFunction

/-! # The distributional Levi form on test functions

We use the real plane Laplacian, i.e. four times the Hermitian Levi form.
Differentiation and evaluation act on test functions, so compact support
stays inside the coordinate domain throughout.
-/
@[expose] public section
noncomputable section
namespace Kahler
open MeasureTheory TopologicalSpace
open scoped Distributions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Plane Laplacian as a continuous endomorphism of test functions. -/
def lineTraceCLM (Ω : Opens E) (v : E) : 𝓓(Ω, ℝ) →L[ℝ] 𝓓(Ω, ℝ) :=
  let ev (w : E) := (ContinuousLinearMap.apply ℝ ℝ w).comp
    (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) w)
  TestFunction.postcompCLM (Ω := Ω) (n := ⊤) (ev v + ev (Complex.I • v)) ∘L
    TestFunction.fderivCLM (Ω := Ω) (F := E →L[ℝ] ℝ) ℝ ⊤ ⊤ ∘L
      TestFunction.fderivCLM (Ω := Ω) (F := ℝ) ℝ ⊤ ⊤

@[simp] theorem lineTraceCLM_apply (Ω : Opens E) (v : E) (g : 𝓓(Ω, ℝ)) (x : E) :
    lineTraceCLM Ω v g x = lineTrace v g x := by
  simp [lineTraceCLM, lineTrace]

variable [MeasurableSpace E] [BorelSpace E]
  (ν : Measure E) (Ω : Opens E) {u : E → ℝ}

/-- A locally integrable potential defines a distribution in each complex direction.
Its values outside the open set need no regularity. -/
def leviFunctionalCLM (hu : LocallyIntegrableOn u Ω ν) (v : E) : 𝓓(Ω, ℝ) →L[ℝ] ℝ :=
  ((TestFunction.integralAgainstBilinCLM (Ω := Ω) (n := ⊤)
    (ContinuousLinearMap.mul ℝ ℝ).flip ν u).comp
    (lineTraceCLM Ω v)).copy (fun g => ∫ x, u x * lineTrace v g x ∂ν) (by
      funext g
      rw [ContinuousLinearMap.coe_comp, Function.comp_apply,
        TestFunction.integralAgainstBilinCLM_eq_integral hu]
      simp [mul_comm])

@[simp] theorem leviFunctionalCLM_apply (hu : LocallyIntegrableOn u Ω ν) (v : E) (g : 𝓓(Ω, ℝ)) :
    leviFunctionalCLM ν Ω hu v g = ∫ x, u x * lineTrace v g x ∂ν := rfl

/-- The underlying linear functional for testing positivity. -/
def leviFunctional (hu : LocallyIntegrableOn u Ω ν) (v : E) : 𝓓(Ω, ℝ) →ₗ[ℝ] ℝ :=
  (leviFunctionalCLM ν Ω hu v).toLinearMap

@[simp] theorem leviFunctional_apply (hu : LocallyIntegrableOn u Ω ν) (v : E) (g : 𝓓(Ω, ℝ)) :
    leviFunctional ν Ω hu v g = ∫ x, u x * lineTrace v g x ∂ν := rfl

end Kahler
