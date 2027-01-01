module

public import Kahler.SmoothInterior
public import Kahler.SmoothPotential
public import Kahler.CoverLaplacian
import Kahler.ChartLapSymbol
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.Positivity

/-! # Smooth regularity of a weighted complex Laplacian

The weight is an arbitrary positive smooth scalar. There is no
compactness hypothesis on the manifold and no global ellipticity
constant. Only the metric and the weight on each closed ball enter.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open ComplexHessian Schauder Set
open PotentialChart (smooth_complexify)
open scoped ContDiff Matrix.Norms.Operator ComplexOrder

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} {g : a.Potential}

/-- A classical solution of `c u − w Δ_g u = f` is smooth when the
metric, positive weight and source are smooth. -/
theorem Smooth.of_weighted_laplacian (hg : g.Smooth)
    (ref : GilbargTrudingerSmooth (2 * Fintype.card ι))
    {w : M → ℝ} (hw : a.SmoothScalar w) (pos : ∀ x, 0 < w x)
    {u : M → ℝ} (hu : ∀ i, ContDiffOn ℝ 2 (u ∘ a.e i) (a.e i).source)
    {c : ℝ} (src : a.SmoothScalar (fun x => c * u x - w x * g.laplacian u x)) :
    a.SmoothScalar u := by
  intro i
  by_cases dim : 0 < Fintype.card ι
  · let e : EuclideanSpace ℝ (Fin (2 * Fintype.card ι)) ≃L[ℝ] (ι → ℂ) :=
      ContinuousLinearEquiv.ofFinrankEq (by
        simp [Module.finrank_pi_fintype, Complex.finrank_real_complex, mul_comm])
    let G := g.metric i
    let ρ := w ∘ a.e i
    let A := fun y => ρ y • principalSymbol (G y)
    have hG : ContDiffOn ℝ ∞ G (a.e i).source := by
      intro y hy
      have h : ContDiffAt ℝ ∞ G y :=
        contDiff_gram ComplexCoordinates.X ComplexCoordinates.Y
          ((smooth_complexify (hg i)).contDiffAt ((a.e i).open_source.mem_nhds hy)) (by simp)
      exact h.contDiffWithinAt
    have sm : ContDiffOn ℝ ∞ A (a.e i).source := by
      refine (hw i).smul ?_
      intro y hy
      have unit := isUnit_iff_ne_zero.mpr (g.metric_det_pos hy).ne'
      exact ((principalSymbol_contDiffAt_order unit ∞).comp y
        (hG.contDiffAt ((a.e i).open_source.mem_nhds hy))).contDiffWithinAt
    refine ref.of_equiv (by positivity) e (a.e i).open_source sm ?_ (c := c) (hu i) ?_
    · intro K compact sub
      obtain ⟨m,hm,lo⟩ := compact.exists_forall_le' ((hw i).continuousOn.mono sub)
        (fun x _ => pos (a.e i x))
      obtain ⟨l,hl,lower⟩ := principalSymbol_lower
        (compact.image_of_continuousOn (hG.continuousOn.mono sub))
        (by rintro _ ⟨x,hx,rfl⟩; exact g.positive _ _ (sub hx))
      refine ⟨m * l,mul_pos hm hl,fun x hx ξ => ?_⟩
      change m * l * ‖ξ‖^2 ≤ ρ x * principalSymbol (G x) (ξ.smulRight ξ)
      rw [mul_assoc]
      exact mul_le_mul (lo x hx) (lower _ (mem_image_of_mem _ hx) ξ)
        (mul_nonneg hl.le (sq_nonneg _)) (pos _).le
    · refine (src i).congr fun y hy => ?_
      have reg := (hu i).contDiffAt ((a.e i).open_source.mem_nhds hy)
      change c * u (a.e i y) - ρ y * principalSymbol (g.metric i y)
          (fderiv ℝ (fderiv ℝ (u ∘ a.e i)) y) =
        c * u (a.e i y) - ρ y * g.laplacian u (a.e i y)
      rw [principalSymbol_apply, ← gram_eq_fromRealSecond reg, g.laplacian_chart_at hy reg]
      rfl
  · have := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_not_pos dim)
    exact (contDiffOn_const (c := (u ∘ a.e i) 0)).congr fun y _ =>
      congrArg (u ∘ a.e i) (Subsingleton.elim y 0)

end Kahler.ComplexCover.Potential
