module

public import Kahler.Pluripotential.ContactObstacle
public import Kahler.UpperTest

/-! # Affine changes of the potential in a chart test -/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover
open ComplexCoordinates ComplexHessian
open PotentialChart (complexify smooth_complexify)

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]

/-- Add the complex Hessian of a global test function to a chart form. -/
def testForm (a : ComplexCover ι κ M) (θ : κ → (ι → ℂ) → Matrix ι ι ℂ)
    (f : M → ℝ) (i : κ) (y : ι → ℂ) :=
  θ i y + gram X Y (complexify (f ∘ a.e i)) y

variable {a : ComplexCover ι κ M} {f : M → ℝ}

omit [DecidableEq ι] in
theorem Twice.affine (hf : a.Twice f) (c s : ℝ) :
    a.Twice (fun x => c * f x - s) :=
  fun i => (contDiffOn_const.mul (hf i)).sub contDiffOn_const

/-- The shift contributes no Hessian. The identity is linear even for
nonpositive scalars, before testing semipositivity. -/
theorem Twice.testForm_affine (hf : a.Twice f)
    (θ : κ → (ι → ℂ) → Matrix ι ι ℂ) (c s : ℝ) {i : κ} {y : ι → ℂ}
    (hy : y ∈ (a.e i).source) :
    a.testForm (fun i y => (c : ℂ) • θ i y) (fun x => c * f x - s) i y =
      (c : ℂ) • a.testForm θ f i y := by
  have d := (smooth_complexify (hf i)).contDiffAt ((a.e i).open_source.mem_nhds hy)
  have lin := gram_real_linear X Y c 0 d d
  simp only [zero_mul, zero_smul, add_zero] at lin
  rw [testForm, testForm, show (fun x => c * f x - s) ∘ a.e i =
    (fun z => c * (f ∘ a.e i) z - s) from rfl, gram_complexify_sub_const, lin,
    smul_add, ← Complex.coe_smul]

end Kahler.ComplexCover
