module

public import Kahler.RealMetricForm
public import Kahler.ChartStep
import Mathlib.Tactic.Ring

/-! # Real metric coefficients on overlapping complex charts

Polarization of the squared speed transports the full real bilinear
form. The chart coefficients inherit two derivatives from a C⁴ potential.
-/

@[expose] public section
namespace Kahler
open MatrixCalculus
open scoped Matrix.Norms.Operator ComplexOrder

variable {ι : Type*} [Fintype ι]

namespace MatrixCalculus

theorem realMetricForm_polarization {G : Matrix ι ι ℂ} (h : G.IsHermitian) (v w : ι → ℂ) :
    2 * realMetricForm G v w = realMetricForm G (v+w) (v+w) -
      realMetricForm G v v - realMetricForm G w w := by
  rw [map_add (realMetricForm G)]
  change _ = realMetricForm G v (v+w) + realMetricForm G w (v+w) - _ - _
  rw [map_add, map_add, realMetricForm_symm h w v]
  ring

/-- Entrywise regularity suffices for regularity in the bilinear operator norm. -/
theorem realMetricForm_contDiffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E → Matrix ι ι ℂ} {x : E} {n : WithTop ℕ∞}
    (h : ∀ i j, ContDiffAt ℝ n (fun y => G y i j) x) :
    ContDiffAt ℝ n (fun y => realMetricForm (G y)) x := by
  have hc : ContDiff ℝ n (realMetricForm (ι := ι)) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Matrix ι ι ℂ)
      (F := (ι → ℂ) →L[ℝ] (ι → ℂ) →L[ℝ] ℝ) realMetricFormCLM
  exact hc.contDiffAt.comp x ((contDiffAt_entries (g := G)).mpr h)

end MatrixCalculus

namespace ComplexCover.Potential

variable {κ X : Type*} [DecidableEq ι] [TopologicalSpace X] {a : ComplexCover ι κ X}
  (k : a.Potential) {i j : κ} {z : ι → ℂ}

theorem contDiffAt_realMetric (hi : z ∈ (a.e i).source) :
    ContDiffAt ℝ 2 (fun y => realMetricForm (k.metric i y)) z :=
  realMetricForm_contDiffAt (contDiffAt_entries.mp
    (ComplexHessian.contDiff_gram (m := 2) ComplexCoordinates.X ComplexCoordinates.Y
      (k.smooth_at hi) (by norm_num)))

theorem realMetric_transition (hi : z ∈ (a.e i).source) (hj : a.e i z ∈ (a.e j).target)
    (v w : ι → ℂ) :
    realMetricForm (k.metric i z) v w = realMetricForm (k.metric j (a.tr i j z))
      (fderiv ℝ (a.tr i j) z v) (fderiv ℝ (a.tr i j) z w) := by
  let D := fderiv ℝ (a.tr i j) z
  have diag (u : ι → ℂ) : realMetricForm (k.metric i z) u u =
      realMetricForm (k.metric j (a.tr i j z)) (D u) (D u) :=
    k.speed_sq_transition hi hj u
  apply mul_left_cancel₀ (two_ne_zero : (2:ℝ) ≠ 0)
  rw [realMetricForm_polarization (G := k.metric i z) (k.positive _ _ hi).isHermitian,
    realMetricForm_polarization (G := k.metric j (a.tr i j z))
      (k.positive _ _ (a.tr_mem hj)).isHermitian,
    diag, diag, diag, map_add D]

end ComplexCover.Potential
end Kahler
