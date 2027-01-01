module

public import Kahler.CoverShift
public import Kahler.CoverRicci

/-! # Invariance of the chosen normal frames under constant shifts

The normalizing linear map depends on the two matrices at the point,
and the quadratic correction on the first metric's first derivatives.
These data stay fixed even at repeated eigenvalues.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open ComplexCoordinates ComplexHessian MatrixCalculus

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} (b u : a.Potential) (c : ℝ) (x : M)

theorem shift_coordinates :
    (b.coordinates (u.shift c) x).map = (b.coordinates u x).map :=
  NormalCoordinates.map_congr_const (b.smooth_at (a.point_mem x)) (u.smooth_at (a.point_mem x))
    (b.positive _ _ (a.point_mem x)) (u.positive _ _ (a.point_mem x))
    (b.smooth_at (a.point_mem x)) ((u.shift c).smooth_at (a.point_mem x))
    (b.positive _ _ (a.point_mem x)) ((u.shift c).positive _ _ (a.point_mem x))
    (c := 0) (by simp) (u.shift_localPotential c _)

theorem shift_coordinates_swap :
    ((u.shift c).coordinates b x).map = (u.coordinates b x).map :=
  NormalCoordinates.map_congr_const (u.smooth_at (a.point_mem x)) (b.smooth_at (a.point_mem x))
    (u.positive _ _ (a.point_mem x)) (b.positive _ _ (a.point_mem x))
    ((u.shift c).smooth_at (a.point_mem x)) (b.smooth_at (a.point_mem x))
    ((u.shift c).positive _ _ (a.point_mem x)) (b.positive _ _ (a.point_mem x))
    (d := 0) (u.shift_localPotential c _) (by simp)

theorem shift_curvature : (b.frame (u.shift c) x).R = (b.frame u x).R := by
  change (fun i j => -fourth X Y (b.localPotential (a.index x) ∘
    (b.coordinates (u.shift c) x).map) 0 j i) = _
  rw [b.shift_coordinates]
  rfl

theorem shift_swapped_metric :
    ((u.shift c).frame b x).g = (u.frame b x).g := by
  change gram X Y (b.localPotential (a.index x) ∘ ((u.shift c).coordinates b x).map) = _
  rw [b.shift_coordinates_swap]
  rfl

theorem shift_swapped_ricci :
    ((u.shift c).frame b x).ricci ((u.shift c).frame b x).g =
    (u.frame b x).ricci (u.frame b x).g :=
  congrArg (fun g => -gram X Y (logDet g) 0) (b.shift_swapped_metric u c x)

end Kahler.ComplexCover.Potential
