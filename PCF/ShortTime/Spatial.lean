module

public import PCF.ShortTime.Elliptic
public import PCF.Linearization.Matrix
public import Kahler.AlgebraDensity
public import Kahler.LogDetDirection
import Mathlib.Tactic.NormNum

/-! # From a normalized elliptic problem to the short-time chart -/
@[expose] public section
noncomputable section
namespace PCF.ParabolicTheory
open Kahler.Parabolic Kahler.MatrixCalculus Function Set Filter
open scoped Topology ContDiff Matrix.Norms.Operator

variable {E F Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Identify the strong Fréchet derivative of H with the geometric
Laplacian by scalar evaluations. A pointwise formula is used only
*after* strong differentiability is established. -/
theorem log_derivative {X ι : Type*} [Fintype ι] [DecidableEq ι] {a : E}
    {H : E → F} (smooth : ContDiffAt ℝ ∞ H a)
    (ev : X → F →L[ℝ] ℝ) (sep : ∀ y z, (∀ x, ev x y = ev x z) → y = z)
    (g : X → E → Matrix ι ι ℂ) (J : X → E →L[ℝ] Matrix ι ι ℂ) (c : X → ℝ)
    (metric : ∀ x, HasFDerivAt (g x) (J x) a)
    (positive : ∀ x, (g x a).det ∈ Complex.slitPlane)
    (density : ∀ x, ∀ᶠ u in 𝓝 a, ev x (H u) = (Complex.log (g x u).det).re - c x)
    (D : E →L[ℝ] F) (lap : ∀ x v, ev x (D v) = relativeReal (g x a) (J x v)) :
    HasStrictFDerivAt H D a := by
  have d := (smooth.differentiableAt (by simp)).hasFDerivAt
  have e : fderiv ℝ H a = D := by
    apply ContinuousLinearMap.ext
    intro v
    apply sep
    intro x
    rw [lap]
    exact Kahler.MatrixCalculus.log_derivative_apply d (ev x) (metric x) (positive x) (density x) v
  rw [← e]
  exact smooth.hasStrictFDerivAt d (by simp)

namespace Poisson
variable (P : Poisson E Y) (ι : E →L[ℝ] F) (H : E → F)

def evolution : Operator E F := ⟨ι, P.U, H, P.pressure⟩

variable [CompleteSpace E] [CompleteSpace Y]
theorem chart {a : E} {D : E →L[ℝ] F} {L C : ℝ} (ha : a ∈ P.U)
    (dh : HasStrictFDerivAt H D a) (heat : Heat ι D L C) :
    Nonempty ((P.evolution ι H).Chart a L) := by
  have smooth := P.smooth_pressure ha
  exact Operator.chart_of_strict heat (P.op.mem_nhds ha) dh
    (smooth.hasStrictFDerivAt (smooth.differentiableAt (by simp)).hasFDerivAt (by simp))

theorem ready (smooth : ∀ a ∈ P.U, ContDiffAt ℝ ∞ H a)
    (heat : ∀ a ∈ P.U, ∃ L > 0, ∃ C, Heat ι (fderiv ℝ H a) L C) :
    (P.evolution ι H).Ready := by
  intro a ha
  obtain ⟨L,hl,C,ht⟩ := heat a ha
  have dh := smooth a ha
  exact ⟨L,hl,P.chart ι H ha
    (dh.hasStrictFDerivAt (dh.differentiableAt (by simp)).hasFDerivAt (by simp)) ht⟩

omit [CompleteSpace E] [CompleteSpace Y] in
/-- A stationary pressure can be recognized by testing a candidate
against the original elliptic equation and its normalization. -/
theorem stationary {a p : E} (ha : a ∈ P.U) (eq : P.residual (a,p) = 0)
    (balance : H a = ι p) : (P.evolution ι H).velocity a = 0 := by
  change H a - ι (P.pressure a) = 0
  rw [(P.solvable ha).unique (P.equation ha) eq, balance, sub_self]

end Poisson
end PCF.ParabolicTheory
