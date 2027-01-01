module

public import Kahler.SquareSobolev
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Tactic.Ring

/-! # Transport of the square Sobolev inequality

The closed ball in the product norm is a square. Both integrals on
its linear image use the pushforward of the same coordinate volume,
so the only change of constant comes from the derivative.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Metric Set

theorem square_sobolev_image {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] (L : (ℝ × ℝ) ≃L[ℝ] V) (x : ℝ × ℝ)
    {r : ℝ} (hr : 0 < r) (F : V → ℝ) (hf : ∀ z ∈ L '' closedBall x r, ContDiffAt ℝ 1 F z) :
    ∃ c : ℝ, (∫ z in L '' closedBall x r, (F z - c)^2 ∂(volume.map L)) ≤
      (4 * ‖L.toContinuousLinearMap‖^2) *
        (∫ z in L '' closedBall x r, ‖fderiv ℝ F z‖ ∂(volume.map L))^2 := by
  have square : closedBall x r =
      Icc (x.1-r) (x.1-r + 2*r) ×ˢ Icc (x.2-r) (x.2-r + 2*r) := by
    rw [← closedBall_prod_same x.1 x.2, Real.closedBall_eq_Icc, Real.closedBall_eq_Icc,
      show x.1-r + 2*r = x.1+r by ring, show x.2-r + 2*r = x.2+r by ring]
  let g (z : ℝ × ℝ) := ‖L.toContinuousLinearMap‖ * ‖fderiv ℝ F (L z)‖
  have reg (z) (hz : z ∈ closedBall x r) := hf _ (mem_image_of_mem L hz)
  have smooth (z) (hz : z ∈ closedBall x r) : ContDiffAt ℝ 1 (F ∘ L) z :=
    (reg z hz).comp z L.contDiff.contDiffAt
  have cont : ContinuousOn g (closedBall x r) := by
    intro z hz
    exact (continuousAt_const.mul
      (((reg z hz).continuousAt_fderiv one_ne_zero).comp L.continuousAt).norm).continuousWithinAt
  have bound (z) (hz : z ∈ closedBall x r) : ‖fderiv ℝ (F ∘ L) z‖ ≤ g z := by
    rw [fderiv_comp z ((reg z hz).differentiableAt one_ne_zero)
      L.hasFDerivAt.differentiableAt, L.fderiv]
    exact ((fderiv ℝ F (L z)).opNorm_comp_le L.toContinuousLinearMap).trans_eq (mul_comm _ _)
  have emb : MeasurableEmbedding L := L.toHomeomorph.measurableEmbedding
  rw [square] at smooth cont bound ⊢
  obtain ⟨c,hc⟩ := square_sobolev (mul_pos zero_lt_two hr)
    (fun z hz => (smooth z hz).contDiffWithinAt) cont bound
    (fun z hz => (smooth z hz).differentiableAt one_ne_zero)
  refine ⟨c,?_⟩
  rw [emb.setIntegral_map, emb.setIntegral_map, preimage_image_eq _ L.injective]
  unfold g at hc
  rw [integral_const_mul, mul_pow, ← mul_assoc] at hc
  exact hc

end Kahler
