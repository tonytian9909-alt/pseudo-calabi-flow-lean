module

public import Kahler.FrameTransition
public import Kahler.FundamentalForm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # The fundamental two-form as a covariant tensor

For a Hermitian matrix the tensor evaluates to the real metric with
the complex structure in the first slot. On arbitrary matrices it retains
the alternating extension of the fundamental form.
-/

@[expose] public section
noncomputable section
namespace Kahler
open ComplexCoordinates MatrixCalculus
open scoped Matrix.Norms.Operator ComplexOrder

namespace Covariant

def formTensor (ι : Type*) [Fintype ι] : Matrix ι ι ℂ →L[ℝ] Tensor (ι → ℂ) 2 :=
  (ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ).comp fundamentalCLM

variable {ι : Type*} [Fintype ι]

@[simp] theorem formTensor_apply (A : Matrix ι ι ℂ) (w : Fin 2 → (ι → ℂ)) :
    formTensor ι A w = fundamental A w := rfl

theorem formTensor_metric {A : Matrix ι ι ℂ} (h : A.IsHermitian) (w : Fin 2 → (ι → ℂ)) :
    formTensor ι A w = realMetricForm A (Complex.I • w 0) (w 1) := by
  have eq : ![w 0,w 1] = w := by funext k; fin_cases k <;> rfl
  rw [formTensor_apply, ← fundamental_metric h, eq]

end Covariant

namespace ComplexCover
open Kahler.Covariant

variable {ι κ M : Type*} [Fintype ι] [TopologicalSpace M] (a : ComplexCover ι κ M)
  {i j : κ} {y : ι → ℂ}

theorem tr_fderiv_smul (hi : y ∈ (a.e i).source) (hj : a.e i y ∈ (a.e j).target)
    (r : ℂ) (v : ι → ℂ) :
    fderiv ℝ (a.tr i j) y (r • v) = r • fderiv ℝ (a.tr i j) y v := by
  have d : DifferentiableAt ℂ (a.tr i j) y :=
    (a.transition i j y hi hj).differentiableAt (by norm_num)
  rw [d.fderiv_restrictScalars ℝ]
  exact map_smul (fderiv ℂ (a.tr i j) y) r v

namespace Potential
variable [DecidableEq ι] {a} (b c : a.Potential)

theorem formTensor_transition (hi : y ∈ (a.e i).source) (hj : a.e i y ∈ (a.e j).target)
    (w : Fin 2 → (ι → ℂ)) :
    formTensor ι (b.metric i y) w =
      formTensor ι (b.metric j (a.tr i j y)) (fderiv ℝ (a.tr i j) y ∘ w) := by
  rw [formTensor_metric (A := b.metric i y) (b.positive _ _ hi).isHermitian,
    formTensor_metric (A := b.metric j (a.tr i j y)) (b.positive _ _ (a.tr_mem hj)).isHermitian,
    b.realMetric_transition hi hj, a.tr_fderiv_smul hi hj]
  rfl

theorem formTensor_sub_transition (hi : y ∈ (a.e i).source) (hj : a.e i y ∈ (a.e j).target)
    (w : Fin 2 → (ι → ℂ)) :
    formTensor ι (b.metric i y - c.metric i y) w =
      formTensor ι (b.metric j (a.tr i j y) - c.metric j (a.tr i j y))
        (fderiv ℝ (a.tr i j) y ∘ w) := by
  rw [map_sub, map_sub, _root_.sub_apply, _root_.sub_apply,
    b.formTensor_transition hi hj, c.formTensor_transition hi hj]

end Potential
end ComplexCover
end Kahler
