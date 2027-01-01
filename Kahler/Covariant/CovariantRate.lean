module

public import Kahler.Covariant.CovariantNorm
public import Kahler.FormTensor
public import Kahler.UniformChartRate

/-! # Exponential decay in the fixed background metric

Bound the scalar field through order k+2 and the fundamental two-form
through order k. The proof also works for the real metric tensor. The
background, compact shrinking and orders determine both comparison
constants before the time or the local representatives are chosen.
-/

@[expose] public section
noncomputable section
namespace Kahler.ComplexCover
open Kahler.Covariant
open scoped ContDiff Matrix.Norms.Operator

variable {ι κ X : Type*} [Fintype ι] [TopologicalSpace X]
  {a : ComplexCover ι κ X} {U : ℝ → X → ℝ}
  {φ ψ : X → ℝ} {δ s : ℝ}
local notation "W" => (ι → ℂ)

def scalarField (a : ComplexCover ι κ X) (φ : X → ℝ) (i : κ) : W → Tensor W 0 :=
  scalarTensor W ∘ (φ ∘ a.e i)

theorem scalarField_tensor (a : ComplexCover ι κ X) (φ : X → ℝ) :
    a.IsTensorField (a.scalarField φ) := by
  intro i j y hi hj w
  exact congrArg φ (a.tr_local hi hj).eq_of_nhds.symm

theorem scalarField_smooth (h : a.SmoothScalar φ) (i : κ) :
    ContDiffOn ℝ ∞ (a.scalarField φ i) (a.e i).source :=
  (scalarTensor W).contDiff.comp_contDiffOn (h i)

namespace Potential
variable [DecidableEq ι] {b u v : a.Potential}

def scalarNorm (b : a.Potential) (φ : X → ℝ) (k : ℕ) : ℝ :=
  b.covariantNorm (a.scalarField φ) k

def formDifference (u v : a.Potential) (i : κ) : W → Tensor W 2 :=
  formTensor ι ∘ (u.metric i - v.metric i)

theorem formDifference_tensor (u v : a.Potential) : a.IsTensorField (u.formDifference v) :=
  fun _ _ _ hi hj => u.formTensor_sub_transition v hi hj

theorem Smooth.metric_sub (hu : u.Smooth) (hv : v.Smooth) (i : κ) :
    ContDiffOn ℝ ∞ (u.metric i - v.metric i) (a.e i).source :=
  fun _ hy => ((hu.chart_metric hy).sub (hv.chart_metric hy)).contDiffWithinAt

theorem formDifference_smooth (hu : u.Smooth) (hv : v.Smooth) (i : κ) :
    ContDiffOn ℝ ∞ (u.formDifference v i) (a.e i).source :=
  ContinuousLinearMap.contDiff (formTensor ι) |>.comp_contDiffOn (hu.metric_sub hv i)

def formNorm (b u v : a.Potential) (k : ℕ) : ℝ :=
  b.covariantNorm (u.formDifference v) k

variable [Finite κ] [CompactSpace X] [T2Space X]

theorem abs_le_scalarNorm (hb : b.Smooth) (h : a.SmoothScalar φ) (k : ℕ) (x : X) :
    |φ x| ≤ b.scalarNorm φ k := by
  have hy := a.point_mem x
  obtain ⟨e,he⟩ := b.exists_frame hy
  have bound := normInFrame_le_covariantNorm hb (scalarField_smooth h)
    (a.scalarField_tensor φ) hy he (Nat.zero_le k)
  simpa [scalarNorm, normInFrame, frameNorm, scalarField, Fintype.sum_unique,
    Real.sqrt_sq_eq_abs, a.point_eq] using bound

/-- One estimate with two independently taken suprema. -/
def CovariantExponentialFrom (b : a.Potential) (U : ℝ → X → ℝ) (ψ : X → ℝ)
    (v : a.Potential) (δ s : ℝ) : Prop :=
  ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ s, ∀ u : a.Potential, b.Represents u (U t) →
    b.scalarNorm (U t - ψ) (k+2) + b.formNorm u v k ≤ C * Real.exp (-δ * t)

theorem ExponentialFrom.covariant (rate : b.ExponentialFrom U ψ δ s) (hb : b.Smooth)
    (reg : ∀ t ≥ s, a.SmoothScalar (U t)) (q : b.Represents v ψ) (hv : a.SmoothScalar ψ) :
    b.CovariantExponentialFrom U ψ v δ s := by
  intro k
  let r := a.shrink
  obtain ⟨A,ha,scalar⟩ := hb.covariant_bound r (scalarTensor W) (k+2)
  obtain ⟨B,hb',form⟩ := hb.covariant_bound (F := Matrix ι ι ℂ) r (formTensor ι) k
  obtain ⟨C,hc,cap⟩ := rate.uniform r k
  refine ⟨(A+B)*C,mul_nonneg (add_nonneg ha hb') hc,fun t ht u p => ?_⟩
  have sm := reg t ht
  have diff : a.SmoothScalar (U t - ψ) := fun i => (sm i).sub (hv i)
  have d := (hb.of_represents p sm).metric_sub (hb.of_represents q hv)
  have cost := mul_nonneg hc (Real.exp_pos (-δ * t)).le
  rw [mul_assoc,add_mul]
  apply add_le_add
  · apply covariantNorm_le
    apply scalar _ diff (a.scalarField_tensor _) _ cost
    intro i y hy j hj
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans
      (cap t ht p q i i y hy y hy j hj 0 (Nat.zero_le _))
  · apply covariantNorm_le
    apply form _ d (u.formDifference_tensor v) _ cost
    intro i y hy l hl
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans
      (cap t ht p q i i y hy y hy 0 (Nat.zero_le _) l hl)

end Potential
end Kahler.ComplexCover
