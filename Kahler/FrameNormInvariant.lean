module

public import Kahler.RealMetricFrame
public import Kahler.FrameTensorNorm
import Mathlib.Analysis.Normed.Module.Multilinear.Curry
import Mathlib.Topology.Algebra.Module.Multilinear.Topology

/-! # Independence of the Hilbert–Schmidt norm from the orthonormal frame

Represent a covector by a vector for the given metric, then change one
tensor slot at a time. No relation with the ambient norm on `E` is needed.
-/

@[expose] public section
noncomputable section
namespace Kahler.Covariant
open Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m d : ℕ}

private theorem sum_components_cons (T : E [×(m + 1)]→L[ℝ] ℝ) (e : Fin d → E) :
    (∑ p : Fin (m + 1) → Fin d, (T (e ∘ p)) ^ 2) =
      ∑ i, ∑ p : Fin m → Fin d, (T.curryLeft (e i) (e ∘ p)) ^ 2 := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m + 1) => Fin d)), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => ?_
  simp only [Fin.consEquiv_apply, Fin.comp_cons, ContinuousMultilinearMap.curryLeft_apply]

namespace IsFrame
variable [FiniteDimensional ℝ E] {B : E →L[ℝ] E →L[ℝ] ℝ}
    {e f : Fin (finrank ℝ E) → E}

/-- The metric dual of a covector can be computed in any one frame. -/
theorem dual (he : IsFrame B e) (L : E →L[ℝ] ℝ) :
    B.flip (∑ i, L (e i) • e i) = L := by
  apply ContinuousLinearMap.coe_injective
  apply he.basis.ext
  intro i
  simp [map_sum, he i]

/-- Parseval's identity for a real covector under a change of metric frame. -/
theorem sum_sq_covector_eq (he : IsFrame B e) (hf : IsFrame B f) (L : E →L[ℝ] ℝ) :
    (∑ i, (L (e i)) ^ 2) = ∑ j, (L (f j)) ^ 2 := by
  have eq := congrArg L (hf.sum_repr (∑ i, L (e i) • e i))
  have h (j) := DFunLike.congr_fun (he.dual L) (f j)
  simp only [ContinuousLinearMap.flip_apply] at h
  simpa only [map_sum, map_smul, smul_eq_mul, h, sq] using eq.symm

/-- Change frames successively on the last `m` slots and on the first slot. -/
theorem sum_sq_components_eq (he : IsFrame B e) (hf : IsFrame B f) (T : E [×m]→L[ℝ] ℝ) :
    (∑ p : Fin m → Fin (finrank ℝ E), (T (e ∘ p)) ^ 2) =
      ∑ p : Fin m → Fin (finrank ℝ E), (T (f ∘ p)) ^ 2 := by
  induction m with
  | zero =>
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [show e ∘ p = f ∘ p from funext fun i => Fin.elim0 i]
  | succ m ih =>
    rw [sum_components_cons T e, sum_components_cons T f]
    calc
      _ = ∑ i, ∑ p : Fin m → Fin (finrank ℝ E), (T.curryLeft (e i) (f ∘ p)) ^ 2 :=
        Finset.sum_congr rfl fun i _ => ih (T.curryLeft (e i))
      _ = _ := by
        rw [Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        exact he.sum_sq_covector_eq hf
          ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => E) ℝ (f ∘ p)).comp T.curryLeft)

/-- The Hilbert–Schmidt norm depends only on the metric and the tensor. -/
theorem frameNorm_eq (he : IsFrame B e) (hf : IsFrame B f) (T : E [×m]→L[ℝ] ℝ) :
    frameNorm T e = frameNorm T f :=
  congrArg Real.sqrt (he.sum_sq_components_eq hf T)

end IsFrame
end Kahler.Covariant
