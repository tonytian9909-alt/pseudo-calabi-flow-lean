module

public import Kahler.Parabolic.ParabolicResponse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Abel

/-! # A finite-time Laplace transform of the inhomogeneous heat equation

The rescaled solution has equal endpoint values. Integrating its derivative
in the weak space recovers the resolvent equation for an integral taken in the
strong space. No strong time derivative is required.
-/
@[expose] public section
namespace Kahler.Parabolic
open Set

theorem hasDerivAt_weight (k t : ℝ) : HasDerivAt (weight k) (weight k t * k) t := by
  simpa only [mul_one] using! ((hasDerivAt_id' t).const_mul k).exp

theorem weight_neg_mul (k t : ℝ) : weight (-k) t * weight k t = 1 := by
  rw [weight, weight, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ι D : E →L[ℝ] F} {a : E} {u : ℝ → E} {k : ℝ} {f : F}

theorem Solves.laplace [CompleteSpace E] [CompleteSpace F]
    (h : Solves ι D 1 a (fun t => weight k t • f) u)
    (endpt : u 1 = weight k 1 • a) :
    (k • ι - D : E →L[ℝ] F) (∫ t in (0:ℝ)..1, weight (-k) t • u t) = f := by
  let L : E →L[ℝ] F := k • ι - D
  let v (t : ℝ) := weight (-k) t • u t
  have cv : ContinuousOn v (Icc 0 1) := (weight_cont (-k)).continuousOn.smul h.cont
  have cw : ContinuousOn (fun t => weight (-k) t • ι (u t)) (Icc 0 1) :=
    (weight_cont (-k)).continuousOn.smul (ι.continuous.comp_continuousOn h.cont)
  have d (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      HasDerivAt (fun s => weight (-k) s • ι (u s)) (f - L (v t)) t := by
    have du := (h.deriv t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    convert (hasDerivAt_weight (-k) t).smul du using 1
    change f - (k • ι (weight (-k) t • u t) - D (weight (-k) t • u t)) = _
    rw [map_smul, map_smul, smul_comm k, smul_add, smul_smul _ (weight k t),
      weight_neg_mul, one_smul, mul_smul, neg_smul, smul_neg]
    abel
  have cl : ContinuousOn (fun t => L (v t)) (Icc 0 1) := L.continuous.comp_continuousOn cv
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one cw d
    ((continuousOn_const.sub cl).intervalIntegrable_of_Icc zero_le_one)
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    (cl.intervalIntegrable_of_Icc zero_le_one), intervalIntegral.integral_const, sub_zero,
    one_smul, L.intervalIntegral_comp_comm (cv.intervalIntegrable_of_Icc zero_le_one),
    endpt, map_smul, smul_smul, weight_neg_mul, one_smul, h.initial,
    show weight (-k) 0 = 1 by simp [weight], one_smul, sub_self] at eq
  exact (sub_eq_zero.mp eq).symm

end Kahler.Parabolic
