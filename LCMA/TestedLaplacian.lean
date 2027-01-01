module

public import LCMA.L2Error
public import Kahler.MovingIntegrability
import Kahler.Heat.HeatLinearity
import Mathlib.Tactic.Ring

/-! # From the moving Laplacian to the weighted distributional source

Tian–Zheng (1.2a)–(1.2b). Here Δ_g u = f is tested against C² functions.
The mean of u can be fixed separately. No derivative or point value of
the L² solution is used, and the source need only be integrable.
-/
@[expose] public section
noncomputable section
namespace LCMA
open Kahler Kahler.ComplexCover MeasureTheory
open scoped ENNReal RealInnerProductSpace

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover ι κ X} {b : a.Potential} {g : b.SameClass} {t : ℝ}
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

local notation "H" => Lp ℝ 2 (b.probability ν)

structure TestedLaplacian (g : b.SameClass) (u : H) (f : X → ℝ) : Prop where
  integrable : Integrable f (g.val.probability ν)
  equation : ∀ ξ : a.Test, (∫ x, u x * g.val.laplacian ξ.val x ∂g.val.probability ν) =
    ∫ x, ξ.val x * f x ∂g.val.probability ν

include w in
theorem TestedLaplacian.classical (g : b.SameClass) (v : a.Test) :
    TestedLaplacian ν g (b.testL2 ν v) (g.val.laplacian v.val) := by
  refine ⟨(g.val.continuous_laplacian v.property).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _), fun ξ => ?_⟩
  have ae : b.testL2 ν v =ᵐ[g.val.probability ν] v.val := by
    rw [← b.energy_volume w ν g]
    exact (b.energyFamily w ν g).ae_volume_iff.mpr (b.testL2_ae ν v)
  rw [integral_congr_ae (ae.mono fun x hx => congrArg (fun y => y * g.val.laplacian ξ.val x) hx)]
  simp only [Potential.probability,integral_smul_measure,
    g.val.integral_laplacian_symm ξ.property v.property w ν]

variable {ν}
variable {u : Lp ℝ 2 (b.probability ν)} {f : X → ℝ}

omit [CompactSpace X] [Nonempty X] in
theorem TestedLaplacian.source_mean (h : TestedLaplacian ν g u f) :
    (∫ x, f x ∂g.val.probability ν) = 0 := by
  simpa [ComplexCover.constant, g.val.laplacian_const] using (h.equation (a.constant 1)).symm

include w

theorem TestedLaplacian.source_integrable (h : TestedLaplacian ν g u f) :
    Integrable (fun x => -(Real.exp (b.ratio g.val x) * f x)) (b.probability ν) := by
  have i := h.integrable
  rw [← b.energy_volume w ν g, MovingSlice.integrable_volume_iff] at i
  exact i.neg

theorem TestedLaplacian.source (h : TestedLaplacian ν g u f) (ξ : a.Test) :
    -distributionL ν g u ξ =
      ∫ x, ξ.val x * -(Real.exp (b.ratio g.val x) * f x) ∂b.probability ν := by
  have eq := h.equation ξ
  rw [← b.energy_volume w ν g, MovingSlice.integral_volume, MovingSlice.integral_volume] at eq
  rw [distributionL_apply]
  simp only [Potential.energyFamily, mul_neg, integral_neg] at eq ⊢
  congr 1
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_)) (eq.trans
    (integral_congr_ae (ae_of_all _ fun x => ?_)))
  all_goals ring

/-- The equality in the test dual, when the source has an L² representative. -/
theorem TestedLaplacian.source_dual (h : TestedLaplacian ν g u f) {F : H}
    (src : F =ᵐ[b.probability ν] fun x => -(Real.exp (b.ratio g.val x) * f x)) :
    -distributionL ν g u = testPairing b ν F := by
  refine LinearMap.ext fun ξ => ?_
  rw [LinearMap.neg_apply, h.source w, testPairing_apply]
  exact integral_congr_ae (src.symm.mono fun x hx => congrArg (ξ.val x * ·) hx)

end LCMA
