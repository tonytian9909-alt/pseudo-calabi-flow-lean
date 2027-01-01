module

public import Kahler.Pluripotential.WeakLeviParts
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic.NormNum

/-! # Integration by parts on a complex disc

The compactly supported factor is global. The other factor only needs
two derivatives on a neighborhood of its support.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Metric Set InnerProductSpace Laplacian

theorem lineTrace_one (f : ℂ → ℝ) : lineTrace 1 f = Δ f := by
  funext x
  simp [lineTrace,laplacian_eq_iteratedFDeriv_complexPlane,iteratedFDeriv_two_apply]

theorem continuousOn_disc_laplacian {u : ℂ → ℝ} {S : Set ℂ}
    (h : ∀ z ∈ S, ContDiffAt ℝ 2 u z) : ContinuousOn (Δ u) S := by
  rw [← lineTrace_one]
  intro z hz
  have d := (((h z hz).fderiv_right (m := 1) (by norm_num)).fderiv_right
    (m := 0) (by norm_num)).continuousAt
  exact ((d.clm_apply continuousAt_const |>.clm_apply continuousAt_const).add
    (d.clm_apply continuousAt_const |>.clm_apply continuousAt_const)).continuousWithinAt

theorem disc_integral_parts {u g : ℂ → ℝ} {U S : Set ℂ} (op : IsOpen U)
    (reg : ∀ z ∈ U, ContDiffAt ℝ 2 u z) (hg : ContDiff ℝ 2 g)
    (compact : HasCompactSupport g) (sub : tsupport g ⊆ U) (inside : tsupport g ⊆ S) :
    (∫ z in S, u z * Δ g z) = ∫ z in S, Δ u z * g z := by
  rw [← lineTrace_one,← lineTrace_one]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero, setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact integral_mul_lineTrace volume op (fun z hz => (reg z hz).contDiffWithinAt)
      hg compact sub 1
  · intro z hz
    rw [image_eq_zero_of_notMem_tsupport (mt (@inside z) hz),mul_zero]
  · intro z hz
    have e : lineTrace 1 g z = 0 := by
      by_contra h
      exact hz (inside (support_lineTrace_subset 1 g h))
    rw [e,mul_zero]

end Kahler
