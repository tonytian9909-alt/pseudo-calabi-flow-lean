module

public import Mathlib.Topology.Algebra.Module.Equiv.Pi
public import Mathlib.Topology.Algebra.Module.Equiv.Prod
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-! # Splitting off one complex line

Coordinate zero is the fiber, and the remaining coordinates form the
base in their original order. Finite products carry the sup metric
and product volume, including the empty base in complex dimension one.
-/
@[expose] public section
noncomputable section
namespace Kahler
open MeasureTheory Metric Set

/-- A complex-linear splitting with the integration variable last. -/
def planeSplit (m : ℕ) : (Fin (m+1) → ℂ) ≃L[ℂ] ((Fin m → ℂ) × ℂ) :=
  (Fin.consEquivL ℂ (fun _ : Fin (m+1) => ℂ)).symm.trans
    (ContinuousLinearEquiv.prodComm ℂ ℂ (Fin m → ℂ))

variable {m : ℕ}

@[simp] theorem planeSplit_fst (z : Fin (m+1) → ℂ) (i : Fin m) :
    (planeSplit m z).1 i = z i.succ := rfl

@[simp] theorem planeSplit_snd (z : Fin (m+1) → ℂ) :
    (planeSplit m z).2 = z 0 := rfl

theorem planeSplit_symm_apply (y : Fin m → ℂ) (w : ℂ) :
    (planeSplit m).symm (y,w) = Fin.cons w y := rfl

@[simp] theorem planeSplit_symm_zero (p : (Fin m → ℂ) × ℂ) :
    (planeSplit m).symm p 0 = p.2 := rfl

@[simp] theorem planeSplit_symm_succ (p : (Fin m → ℂ) × ℂ) (i : Fin m) :
    (planeSplit m).symm p i.succ = p.1 i := by
  rw [← planeSplit_fst ((planeSplit m).symm p) i,ContinuousLinearEquiv.apply_symm_apply]

theorem measurePreserving_planeSplit (m : ℕ) :
    MeasurePreserving (planeSplit m) volume (volume.prod volume) :=
  Measure.measurePreserving_swap.comp
    (volume_preserving_piFinSuccAbove (fun _ : Fin (m+1) => ℂ) 0)

theorem measurePreserving_planeSplit_symm (m : ℕ) :
    MeasurePreserving (planeSplit m).symm (volume.prod volume) volume :=
  MeasurePreserving.symm (planeSplit m).toHomeomorph.toMeasurableEquiv
    (measurePreserving_planeSplit m)

theorem isometry_planeSplit (m : ℕ) : Isometry (planeSplit m) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [Prod.dist_eq]
  refine le_antisymm (max_le ((dist_pi_le_iff dist_nonneg).mpr fun i =>
    dist_le_pi_dist x y i.succ) (dist_le_pi_dist x y 0)) ?_
  apply (dist_pi_le_iff (le_max_of_le_right dist_nonneg)).mpr
  exact Fin.cases (le_max_right _ _) fun i =>
    (dist_le_pi_dist (planeSplit m x).1 (planeSplit m y).1 i).trans (le_max_left _ _)

theorem planeSplit_image_ball (x : Fin (m+1) → ℂ) (r : ℝ) :
    planeSplit m '' ball x r =
      ball (planeSplit m x).1 r ×ˢ ball (planeSplit m x).2 r := by
  let e : (Fin (m+1) → ℂ) ≃ᵢ ((Fin m → ℂ) × ℂ) :=
    ⟨(planeSplit m).toEquiv,isometry_planeSplit m⟩
  rw [ball_prod_same]
  exact e.image_ball x r

theorem planeSplit_fst_image_ball (x : Fin (m+1) → ℂ) (r : ℝ) :
    (fun z => (planeSplit m z).1) '' ball x r = ball (planeSplit m x).1 r := by
  change (Prod.fst ∘ planeSplit m) '' ball x r = _
  rw [Set.image_comp, planeSplit_image_ball]
  rcases lt_or_ge 0 r with h | h
  · exact fst_image_prod _ (nonempty_ball.mpr h)
  simp [ball_eq_empty.mpr h]

end Kahler
