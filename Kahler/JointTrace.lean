module

public import Kahler.SmoothPotential
public import Kahler.CoverResolvent
public import Kahler.LinearizedPotential

/-! # Smoothness of a fixed metric trace up to parameter endpoints

Only the spatial Hessian has to vary smoothly with the parameter.
Time-dependent additive constants in the potentials need no regularity.
-/

@[expose] public section
namespace Kahler
open scoped ContDiff Matrix.Norms.Operator

theorem MatrixCalculus.contDiffOn_entries {E ι 𝕜 : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] [RCLike 𝕜]
    {s : Set E} {m : WithTop ℕ∞} {g : E → Matrix ι ι 𝕜} :
    ContDiffOn ℝ m g s ↔ ∀ i j, ContDiffOn ℝ m (fun x => g x i j) s := by
  let e : (ι → ι → 𝕜) ≃L[ℝ] Matrix ι ι 𝕜 :=
    (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
  rw [← e.symm.comp_contDiffOn_iff, contDiffOn_pi]
  exact forall_congr' fun _ => contDiffOn_pi

namespace ComplexCover.Potential
open MatrixCalculus
open scoped ComplexOrder

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X]
  {a : ComplexCover ι κ X} {b : a.Potential}

/-- Trace a jointly smooth family of spatial Hessians against a fixed smooth
metric. The parameter set need not be open. -/
theorem joint_laplacian_of_hessian (hb : b.Smooth) {I : Set ℝ} {U : ℝ → X → ℝ}
    (reg : ∀ t ∈ I, a.Twice (U t))
    (smooth : ∀ i (j k : ι), ContDiffOn ℝ ∞
      (fun z : ℝ × (ι → ℂ) => a.hessian (U z.1) i z.2 j k) (I ×ˢ (a.e i).source))
    (i : κ) :
    ContDiffOn ℝ ∞ (fun z : ℝ × (ι → ℂ) => b.laplacian (U z.1) (a.e i z.2))
      (I ×ˢ (a.e i).source) := by
  have inv : ContDiffOn ℝ ∞ (fun y => (b.metric i y)⁻¹) (a.e i).source := by
    intro y hy
    have h := (PotentialChart.smooth_complexify (hb i)).contDiffAt
      ((a.e i).open_source.mem_nhds hy)
    have g : ContDiffAt ℝ ∞ (b.metric i) y :=
      ComplexHessian.contDiff_gram ComplexCoordinates.X ComplexCoordinates.Y h (by simp)
    exact (contDiff_inv g (isUnit_iff_ne_zero.mpr
      (b.metric_det_pos hy).ne')).contDiffWithinAt
  have hess : ContDiffOn ℝ ∞ (fun z : ℝ × (ι → ℂ) => a.hessian (U z.1) i z.2)
      (I ×ˢ (a.e i).source) := contDiffOn_entries.mpr (smooth i)
  have mat := (inv.comp (contDiffOn_snd (s := I ×ˢ (a.e i).source)) (fun _ hz => hz.2)).mul hess
  have tr := (Matrix.traceLinearMap ι ℝ ℂ).toContinuousLinearMap.contDiff.comp_contDiffOn mat
  exact (Complex.reCLM.contDiff.comp_contDiffOn tr).congr fun z hz =>
    b.laplacian_chart (reg z.1 hz.1) hz.2

end ComplexCover.Potential
end Kahler
