module

public import Kahler.CoverShiftFrame
public import PCF.W1pEstimate.Evolution.CoverPath
import Mathlib.Tactic.Ring

/-! # Fixing a gauge along the potential path

Both representatives vanish at the same point. This only changes
the spatially constant term of the velocity equation. The Poisson
equation and the two curvature inequalities use exactly their original
constants. No derivative of the pressure in time is required.
-/
@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.CoverPath
open Kahler Set
open scoped Topology

variable {n : ℕ} {κ M : Type*} [MetricSpace M] {a : ComplexCover (Fin n) κ M}
  {b : a.Potential} (f : CoverPath b) (o : M) {I : Set ℝ} {t m C : ℝ}

/-- Center each slice at a single spatial point fixed for the entire path. -/
def center : CoverPath b where
  u r := (f.u r).shift (f.φ r o)
  φ r x := f.φ r x - f.φ r o
  P r x := f.P r x - f.P r o
  represents r := (f.represents r).shift (f.φ r o)
  pressure r i := (f.pressure r i).sub contDiffOn_const

theorem center_density (r : ℝ) : (f.center o).F r = f.F r :=
  b.shift_ratio (f.u r) (f.φ r o)

theorem center_curvature (r : ℝ) (x : M) :
    (b.frame ((f.center o).u r) x).R = (b.frame (f.u r) x).R :=
  b.shift_curvature (f.u r) (f.φ r o) x

variable {f}

theorem Joint.center (d : f.Joint I) (op : IsOpen I) : (f.center o).Joint I := by
  intro i p hp
  have dh : ContDiffAt ℝ 4 (fun s => f.φ s o) p.1 :=
    a.time_at (φ := f.φ) (fun j y hy => f.joint_potential op d hp.1 j y hy) o
  exact ((d i p hp).sub (dh.comp p contDiffAt_fst).contDiffWithinAt)

def At.center (v : f.At t m) : (f.center o).At t m where
  offset := -f.F t o
  flow x := by
    rw [center_density]
    change HasDerivAt (fun r => f.φ r x - f.φ r o)
      (f.F t x + (f.P t x - f.P t o) + -f.F t o) t
    convert (v.flow x).sub (v.flow o) using 1
    ring
  pressure i := (v.pressure i).sub contDiffOn_const
  poisson x := by
    let u := f.u t
    let c := f.φ t o
    change (u.shift c).laplacian (fun y => f.P t y - f.P t o) x =
      m - (((u.shift c).frame b x).ricci ((u.shift c).frame b x).g).trace.re
    rw [u.shift_laplacian, b.shift_swapped_ricci]
    exact v.poisson x

theorem Ricci.center (h : f.Ricci t C) : (f.center o).Ricci t C := by
  intro x
  dsimp only [CoverPath.center]
  rw [b.shift_swapped_ricci, b.shift_swapped_metric]
  exact h x

end PCF.ContinuationEstimates.CoverPath
