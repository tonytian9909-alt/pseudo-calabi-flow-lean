module

public import Kahler.GradientKato
public import Kahler.Sobolev.SurfaceW22
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Regularizing the complex gradient length

For a C² function the squared length is C¹, even where the gradient
vanishes. The pointwise Kato inequality below uses the full real Hessian
in the normal coordinates of the same metric, in any complex dimension.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open ComplexCoordinates Filter
open scoped Topology

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} (b : a.Potential) {f : M → ℝ}

/-- The scalar chain rule only needs a derivative at the value in question. -/
theorem gradEnergy_comp_of_hasDerivAt
    (hf : ∀ i, ContDiffOn ℝ 1 (f ∘ a.e i) (a.e i).source) (x : M)
    {g : ℝ → ℝ} {r : ℝ} (hg : HasDerivAt g r (f x)) :
    b.gradEnergy (g ∘ f) x = r^2 * b.gradEnergy f x := by
  have df : ContDiffAt ℝ 1 (f ∘ b.param b x) 0 :=
    ((hf (a.index x)).contDiffAt ((a.e _).open_source.mem_nhds
      (b.param_mem b x).self_of_nhds)).comp 0
        (((b.coordinates b x).coord.smooth_at.restrict_scalars ℝ).of_le (by norm_num))
  have d : HasDerivAt g r ((f ∘ b.param b x) 0) := by rwa [Function.comp_apply,b.param_center]
  exact ScalarHessian.gradientSquare_comp X Y (b.frame b x).w
    (df.differentiableAt one_ne_zero) d

theorem gradEnergy_c1 (hf : a.Twice f) (i : κ) :
    ContDiffOn ℝ 1 (b.gradEnergy f ∘ a.e i) (a.e i).source := by
  have e : (fun z => ((b.frame b z).normSq (b.pull b f z) 0).re) = b.gradEnergy f :=
    funext (b.frame_normSq_swap b (fun j => (hf j).of_le (by norm_num)))
  rw [← e]
  exact b.frame_normSq_regularity b (by norm_num) (by norm_num) hf i

/-- Pointwise differential estimate prior to any regularization. -/
theorem gradEnergy_gradient_bound (hf : a.Twice f) (x : M) :
    b.gradEnergy (b.gradEnergy f) x ≤ b.gradEnergy f x * b.normalHessianSq f x := by
  have h₁ (i : κ) : ContDiffOn ℝ 1 (f ∘ a.e i) (a.e i).source := (hf i).of_le (by norm_num)
  have e : (fun z => ((b.frame b z).normSq (b.pull b f z) 0).re) = b.gradEnergy f :=
    funext (b.frame_normSq_swap b h₁)
  have germ := b.frame_normSq b h₁ x
  rw [e] at germ
  let s := b.frame b x
  let P := b.pull b f x
  have eq : s.normSq P =ᶠ[𝓝 s.x] b.pull b (b.gradEnergy f) x := germ
  have bound := s.normSq_gradient_bound (P := P) (b.smooth_pull b (by norm_num) hf x)
  rw [(s.normSq_congr eq).self_of_nhds] at bound
  rw [b.normalHessianSq_eq hf,← b.frame_mixedEnergy hf]
  exact (b.frame_normSq_swap b (b.gradEnergy_c1 hf) x).symm.trans_le
    (bound.trans_eq (congrArg (fun r => r * (2 * (s.pureEnergy P + s.mixedEnergy P)))
      (b.frame_normSq_swap b h₁ x)))

def regularizedLength (f : M → ℝ) (x : M) : ℝ := Real.sqrt (1 + b.length f x ^ 2)

theorem length_le_regularizedLength (f : M → ℝ) (x : M) :
    b.length f x ≤ b.regularizedLength f x :=
  Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one)

theorem regularizedLength_sq (f : M → ℝ) (x : M) :
    b.regularizedLength f x ^ 2 = 1 + b.length f x ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem regularizedLength_c1 (hf : a.Twice f) (i : κ) :
    ContDiffOn ℝ 1 (b.regularizedLength f ∘ a.e i) (a.e i).source := by
  have eq : b.regularizedLength f = fun x => Real.sqrt (1 + b.gradEnergy f x) := by
    funext x
    rw [regularizedLength,b.length_energy]
  rw [eq]
  exact (contDiffOn_const.add (b.gradEnergy_c1 hf i)).sqrt fun _ _ =>
    (add_pos_of_pos_of_nonneg zero_lt_one (b.gradEnergy_nonneg _ _)).ne'

/-- Differentiating the square avoids dividing by the gradient length.
The factor four converts both complex gradients to real conventions. -/
theorem regularizedLength_kato (hf : a.Twice f) (x : M) :
    4 * b.length (b.regularizedLength f) x ^ 2 ≤ b.normalHessianSq f x := by
  let g (t : ℝ) := t^2 - 1
  have d (t : ℝ) : HasDerivAt g (2*t) t := by
    simpa [g] using (hasDerivAt_pow 2 t).sub_const (1 : ℝ)
  have e : g ∘ b.regularizedLength f = b.gradEnergy f := by
    funext y
    simp [g,b.regularizedLength_sq,b.length_energy]
  have chain := b.gradEnergy_comp_of_hasDerivAt (b.regularizedLength_c1 hf) x (d _)
  rw [e,mul_pow,b.regularizedLength_sq,b.length_energy] at chain
  have cap := b.gradEnergy_gradient_bound hf x
  rw [chain] at cap
  rw [b.length_energy]
  apply (mul_le_mul_iff_right₀ (add_pos_of_pos_of_nonneg zero_lt_one (b.gradEnergy_nonneg f x))).mp
  linarith only [cap,b.normalHessianSq_nonneg f x]

theorem regularizedLength_energy (hf : a.Twice f) (x : M) :
    b.length (b.regularizedLength f) x ^ 2 ≤ b.normalHessianSq f x := by
  exact (le_mul_of_one_le_left (sq_nonneg _) (by norm_num : (1 : ℝ) ≤ 4)).trans
    (b.regularizedLength_kato hf x)

end Kahler.ComplexCover.Potential
