module

public import PCF.CkAlphaEstimate.LocalSystem
import Kahler.ComplexHessianMap
import Kahler.DirectionalNorm
import Kahler.DetDerivative
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Spatial derivatives of the local log determinant

The second derivative lies in a compact ball of real bilinear forms.
Intersecting with the lower metric bound keeps the logarithm smooth
on an open neighborhood of that compact set.
-/
@[expose] public section
noncomputable section
namespace PCF.ParabolicTheory.Higher
open Kahler Spatial Set Metric Filter
open scoped ContDiff ComplexOrder Matrix.Norms.Operator Topology

variable {n : ℕ}
local notation "W" => Point n
local notation "Hess" => (W →L[ℝ] W →L[ℝ] ℝ)
local instance : NormedAddCommGroup Hess := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ Hess := ContinuousLinearMap.toNormedSpace

private def logHess (D : Hess) := Real.log (ComplexHessian.fromRealSecond D).det.re

private def admissible (n : ℕ) :=
  {D : (Point n →L[ℝ] Point n →L[ℝ] ℝ) | 0 < (ComplexHessian.fromRealSecond D).det.re}

private theorem admissible_open : IsOpen (admissible n) :=
  isOpen_lt continuous_const (ComplexHessian.fromRealSecond.continuous.matrix_det.re)

private theorem logHess_smooth : ContDiffOn ℝ ∞ logHess (admissible n) := by
  intro D h
  have det := MatrixCalculus.contDiffAt_det
    (ComplexHessian.fromRealSecond.contDiff.contDiffAt (x := D) (n := ∞))
  exact ((Complex.reCLM.contDiff.contDiffAt.comp D det).log
    (ne_of_gt (show 0 < (ComplexHessian.fromRealSecond D).det.re from h))).contDiffWithinAt

private theorem logHess_bounds (R : Range n) (K : ℝ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ D : Hess, ‖D‖ ≤ K →
      (ComplexHessian.fromRealSecond D - R.lo).PosSemidef →
      ∀ j ≤ k, ‖iteratedFDeriv ℝ j logHess D‖ ≤ C := by
  let := FiniteDimensional.proper ℝ Hess
  let S := closedBall (0 : Hess) K ∩
    {D | (ComplexHessian.fromRealSecond D - R.lo).PosSemidef}
  have compact : IsCompact S := (isCompact_closedBall _ _).inter_right
    (isClosed_setOfPred_posSemidef.preimage
      (ComplexHessian.fromRealSecond.continuous.sub continuous_const))
  have sub : S ⊆ admissible n := by
    intro D h
    have pos := R.lo_pos.add_posSemidef h.2
    rw [add_sub_cancel] at pos
    exact (Complex.pos_iff.mp pos.det_pos).1
  have cap (j : Fin (k+1)) : ∃ C : ℝ, ∀ D ∈ S, ‖iteratedFDeriv ℝ j.val logHess D‖ ≤ C :=
    compact.exists_bound_of_continuousOn fun D h =>
      ((logHess_smooth.contDiffAt (admissible_open.mem_nhds (sub h))).continuousAt_iteratedFDeriv
        (by simp)).continuousWithinAt
  choose C bound using cap
  obtain ⟨B,hB⟩ := (finite_range C).bddAbove
  refine ⟨max B 0,le_max_right _ _,fun D hd h j hj => ?_⟩
  exact (bound ⟨j,Nat.lt_succ_of_le hj⟩ D ⟨by rwa [mem_closedBall, dist_zero_right],h⟩).trans
    ((hB (mem_range_self _)).trans (le_max_left _ _))

/-- Unnormalized chart term in the velocity. -/
def localLog (u : Scalar n) (x : W) := Real.log (metric u x).det.re

theorem log_bound (R : Range n) (K : ℝ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {U : Set W} {α : ℝ} {u : Scalar n},
      IsOpen U → Slice R U u → Bound α U K (k+2) u →
      (∀ x ∈ U, ContDiffAt ℝ ∞ u x) → ∀ x ∈ U, ContDiffAt ℝ ∞ (localLog u) x ∧
        ∀ j ≤ k, ‖iteratedFDeriv ℝ j (localLog u) x‖ ≤ C := by
  obtain ⟨B,hB,cap⟩ := logHess_bounds R K k
  let L := max 1 K
  have one : 1 ≤ L := le_max_left _ _
  have lp : 0 < L := zero_lt_one.trans_le one
  refine ⟨k.factorial * B * L^k,by positivity,?_⟩
  intro U α u op sl bound smooth
  let d := fderiv ℝ (fderiv ℝ u)
  have eq (x) (hx : x ∈ U) : metric u x = ComplexHessian.fromRealSecond (d x) :=
    ComplexHessian.gram_eq_fromRealSecond (sl.reg x hx)
  have into : MapsTo d U (admissible n) := by
    intro x hx
    change 0 < (ComplexHessian.fromRealSecond (d x)).det.re
    rw [← eq x hx]
    exact (Complex.pos_iff.mp (sl.pos _ hx).det_pos).1
  have reg : ContDiffOn ℝ ∞ d U := fun x hx =>
    (((smooth x hx).fderiv_right (m := ∞) (by simp)).fderiv_right (by simp)).contDiffWithinAt
  intro x hx
  have germ : localLog u =ᶠ[𝓝 x] logHess ∘ d := by
    filter_upwards [op.mem_nhds hx] with y hy
    rw [localLog,eq y hy]
    rfl
  refine ⟨((logHess_smooth.comp reg into).contDiffAt
    (op.mem_nhds hx)).congr_of_eventuallyEq germ,fun j hj => ?_⟩
  have dx (i : ℕ) (hi : i ≤ k) : ‖iteratedFDeriv ℝ i d x‖ ≤ K := by
    unfold d
    rw [norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_fderiv]
    exact bound.iterated op smooth (by omega) hx
  have dn := dx 0 (Nat.zero_le _)
  rw [norm_iteratedFDeriv_zero] at dn
  have lower := sl.lower x hx
  rw [eq x hx] at lower
  rw [(germ.iteratedFDeriv ℝ j).eq_of_nhds, ← iteratedFDerivWithin_of_isOpen j op hx]
  refine (norm_iteratedFDerivWithin_comp_le logHess_smooth reg (by simp)
    admissible_open.uniqueDiffOn op.uniqueDiffOn into hx (C := B) (D := L) ?_ ?_).trans ?_
  · intro i hi
    rw [iteratedFDerivWithin_of_isOpen i admissible_open (into hx)]
    exact cap _ dn lower i (hi.trans hj)
  · intro i pos hi
    rw [iteratedFDerivWithin_of_isOpen i op hx]
    exact (dx i (hi.trans hj)).trans ((le_max_right _ _).trans (le_self_pow₀ one (by omega)))
  · exact mul_le_mul (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      (Nat.factorial_le hj)) hB) (pow_le_pow_right₀ one hj) (by positivity) (by positivity)

end PCF.ParabolicTheory.Higher
