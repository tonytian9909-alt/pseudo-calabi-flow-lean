module

public import Kahler.SmoothBranch
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # Smooth determinants and logarithmic densities in function algebras

For the real algebra, injectivity of the exponential can be tested by
point evaluations. No globally defined logarithm on the algebra is needed.
-/
@[expose] public section
namespace Kahler.AlgebraDensity
open Set Filter Function NormedSpace
open scoped Topology ContDiff

variable {ι X E A B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedCommRing A] [NormedAlgebra ℝ A] [NormedCommRing B] [NormedAlgebra ℝ B]

private theorem product (s : Finset ι) (f : ι → E → A) {a : E}
    (h : ∀ i, ContDiffAt ℝ ∞ (f i) a) :
    ContDiffAt ℝ ∞ (fun x => ∏ i ∈ s, f i x) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact contDiffAt_const
  | @insert i s hi ih =>
    simp_rw [Finset.prod_insert hi]
    exact (h i).mul ih

theorem determinant [Fintype ι] [DecidableEq ι] {g : E → Matrix ι ι A} {a : E}
    (h : ∀ i j, ContDiffAt ℝ ∞ (fun x => g x i j) a) :
    ContDiffAt ℝ ∞ (fun x => (g x).det) a := by
  simp_rw [Matrix.det_apply']
  apply ContDiffAt.sum
  intro σ _
  exact contDiffAt_const.mul (product _ (fun i x => g x (σ i) i) (fun i => h _ _))

variable [CompleteSpace B]

omit [NormedAlgebra ℝ B] [CompleteSpace B] in
theorem exp_injective (ev : X → B → ℝ)
    (separates : ∀ u v, (∀ x, ev x u = ev x v) → u = v)
    (eval : ∀ x v, ev x (exp v) = Real.exp (ev x v)) :
    Injective (exp : B → B) := by
  intro u v h
  apply separates
  intro x
  exact Real.exp_injective (by rw [← eval,← eval,h])

theorem log_smooth (inj : Injective (exp : B → B)) {H f : E → B} {a : E}
    (density : ∀ᶠ x in 𝓝 a, exp (H x) = f x)
    (smooth : ContDiffAt ℝ ∞ f a) : ContDiffAt ℝ ∞ H a := by
  let +nondep : NormedAlgebra ℚ B := NormedAlgebra.restrictScalars ℚ ℝ B
  have inv : Bijective (exp (H a) • (1 : B →L[ℝ] B)) := by
    have e : exp (H a) * exp (-H a) = 1 := by rw [← exp_add, add_neg_cancel,exp_zero]
    constructor
    · intro u v h
      exact (isUnit_exp (H a)).mul_right_inj.mp h
    · intro y
      refine ⟨exp (-H a) * y, ?_⟩
      change exp (H a) * (exp (-H a) * y) = y
      rw [← mul_assoc,e,one_mul]
  obtain ⟨z,_,hz,he⟩ := SmoothBranch.lift
    (exp_analytic (𝕂 := ℝ) (H a)).contDiffAt hasFDerivAt_exp inv density.self_of_nhds smooth
  exact hz.congr_of_eventuallyEq ((density.and he).mono fun _ h => inj (h.1.trans h.2.symm))

/-- Affine Hessian entries in finitely many patches. The continuous linear
maps include the background normalization and gluing of real parts. -/
theorem from_charts {κ : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    (ev : X → B → ℝ) (sep : ∀ u v, (∀ x, ev x u = ev x v) → u = v)
    (eval : ∀ x v, ev x (exp v) = Real.exp (ev x v))
    (g : κ → E → Matrix ι ι A) (b : κ → Matrix ι ι A)
    (J : κ → ι → ι → E →L[ℝ] A) (read : κ → A →L[ℝ] B)
    {H : E → B} {a : E}
    (aff : ∀ᶠ u in 𝓝 a, ∀ i j k, g i u j k = b i j k + J i j k u)
    (density : ∀ᶠ u in 𝓝 a, exp (H u) = ∑ i, read i (g i u).det) :
    ContDiffAt ℝ ∞ H a := by
  apply log_smooth (exp_injective ev sep eval) density
  apply ContDiffAt.sum
  intro i _
  refine (read i).contDiff.contDiffAt.comp a (determinant (g := g i) fun j k => ?_)
  exact (contDiffAt_const.add (J i j k).contDiff.contDiffAt).congr_of_eventuallyEq
    (aff.mono fun _ h => h i j k)

end Kahler.AlgebraDensity
