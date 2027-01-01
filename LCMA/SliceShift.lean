module

public import LCMA.ShiftedCover
public import Kahler.RepresentedOperators
public import Kahler.CoverShift

/-! # Transport of a projected Poisson problem under a constant shift -/
@[expose] public section
noncomputable section
namespace PCF
open Kahler MeasureTheory

section
variable {I κ X E Y : Type*} [Fintype I] [DecidableEq I] [MetricSpace X]
  {a : ComplexCover I κ X} {b : a.Potential} {g k : b.SameClass}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The same realization works for representatives agreeing up to a
constant on chart sources, even if their off-chart extensions differ. -/
def LCMA.SlicePoisson.of_shift (p : LCMA.SlicePoisson k E Y) {d : ℝ}
    (eq : (g.val.shift d).Represents k.val 0) : LCMA.SlicePoisson g E Y where
  L := p.L
  one := p.one
  onto := p.onto
  kernel := p.kernel
  constants := p.constants
  space := { p.space with
    lap := by
      intro v x
      rw [p.space.lap, ← (eq.ratio_eq_of_zero b |>.trans (b.shift_ratio g.val d)),
        ← (eq.laplacian_eq_of_zero.trans (g.val.shift_laplacian_op d))] }

end

end PCF
