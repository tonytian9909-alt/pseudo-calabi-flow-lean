module

public import Kahler.Parabolic.FrozenCover
public import Kahler.TimeLift

/-! # A normalized time lift in one fixed point chart

The point coordinates are chosen once at t. The lift at r agrees
with the potential for r up to a spatial constant near the centre.
-/
@[expose] public section
noncomputable section
namespace Kahler
open Filter ComplexHessian ComplexCoordinates MatrixCalculus
open scoped Topology

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace ComplexCover.Potential
variable [Fintype ι] [DecidableEq ι] {κ M : Type*} [TopologicalSpace M]
  {a : ComplexCover ι κ M} {b : a.Potential} {u : ℝ → a.Potential}
  {φ : ℝ → M → ℝ} (h : ∀ r, b.Represents (u r) (φ r))
  (t c : ℝ) (x : M) (r : ℝ)

/-- A change of velocity normalization by c does not change the metric. -/
def lift (b : a.Potential) (u : ℝ → a.Potential) (φ : ℝ → M → ℝ)
    (t c : ℝ) (x : M) :=
  TimeLift.lift ((u t).frame b x).b (fun s y => φ s ((u t).param b x y)) t c

include h

theorem lift_germ :
    b.lift u φ t c x r =ᶠ[𝓝 0]
      fun z => (u t).frozen b (u r) x z + (↑(-((r-t)*c)) : ℂ) := by
  filter_upwards [(u t).param_mem b x] with z hz
  let y := ((u t).coordinates b x).map z
  let i := a.index x
  change ((u t).v i y : ℂ) + ↑(φ r (a.e i y) - φ t (a.e i y) - (r-t)*c) =
    ((u r).v i y : ℂ) + _
  rw [← h r i y hz, ← h t i y hz, ← Complex.ofReal_add, ← Complex.ofReal_add]
  exact congrArg Complex.ofReal (by ring)

theorem lift_metric :
    gram X Y (b.lift u φ t c x r) =ᶠ[𝓝 0] gram X Y ((u t).frozen b (u r) x) :=
  (lift_germ h t c x r).eventuallyEq_nhds.mono fun _ hz => gram_congr_const X Y hz

theorem lift_log :
    ((u t).frame b x).evolvingLog (b.lift u φ t c x) r =ᶠ[𝓝 0]
      (u t).pull b (b.ratio (u r)) x := by
  filter_upwards [lift_metric h t c x r, (u t).frozen_log b (u r) x] with z hm he
  exact (congrArg (fun G : Matrix ι ι ℂ =>
    Complex.log G.det - logDet ((u t).frame b x).g z) hm).trans he

theorem lift_norm :
    let s := (u t).frame b x
    let q := (u r).frame b x
    let U := b.lift u φ t c x
    s.evolvingNorm U (s.evolvingLog U) r = (q.normSq q.reverseLogDensity 0).re := by
  let s := (u t).frame b x
  let U := b.lift u φ t c x
  change (s.gradientTensor (s.evolvingLog U r) 0 * (gram X Y (U r) 0)⁻¹).trace.re = _
  rw [show gram X Y (U r) 0 = _ from (lift_metric h t c x r).eq_of_nhds]
  exact (u t).frozen_norm_of_germ b (u r)
    (fun i => (b.smooth_ratio (u r) i).of_le (by norm_num)) x
    (lift_log h t c x r) (b.reverse_germ (u r) x)

end ComplexCover.Potential
end Kahler
