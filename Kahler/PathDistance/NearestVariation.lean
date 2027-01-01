module

public import Kahler.PathDistance.OrbitMinimum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-! # Variation of a nearest point with the target

The minimum distance is 1-Lipschitz on a pseudometric slice. A
Pythagorean inequality at one fixed target also controls the motion of
nearest points. The varying targets require no curvature comparison or
uniqueness, and the ambient type carries no topology.
-/
@[expose] public section
namespace Kahler.PseudoMetricOn
open Set Filter
open scoped Topology

variable {X : Type*} {d : X → X → ℝ} {S O : Set X} (h : PseudoMetricOn d S)
  {x y p q : X}
include h

/-- Compare the minimum values by exchanging the two competitors. -/
theorem nearest_value_lipschitz (sub : O ⊆ S) (hx : x ∈ S) (hy : y ∈ S)
    (hp : p ∈ O) (hq : q ∈ O)
    (near : ∀ z ∈ O, d x p ≤ d x z) (near' : ∀ z ∈ O, d y q ≤ d y z) :
    |d x p - d y q| ≤ d x y := by
  refine abs_sub_le_iff.mpr ⟨sub_le_iff_le_add.mpr ((near q hq).trans
    (h.triangle hx hy (sub hq))), ?_⟩
  rw [h.symm hx hy]
  exact sub_le_iff_le_add.mpr ((near' p hp).trans (h.triangle hy hx (sub hp)))

/-- A single comparison at each target suffices. In particular, q may
be any competitor at least as good as p for the new target y. -/
theorem variation_sq_of_le (hx : x ∈ S) (hy : y ∈ S) (hp : p ∈ S) (hq : q ∈ S)
    (gap : d x p ^ 2 + d p q ^ 2 ≤ d x q ^ 2) (cmp : d y q ≤ d y p) :
    d p q ^ 2 ≤ 4 * d x y * (d x p + d x y) := by
  have upper := (h.triangle hx hy hq).trans
    (add_le_add le_rfl (cmp.trans (h.triangle hy hx hp)))
  rw [h.symm hy hx] at upper
  have sq := pow_le_pow_left₀ (h.nonneg hx hq) upper 2
  linarith only [gap, sq]

/-- The bound depends only on the displacement and the residual of
the fixed target. No size bound for the varying target is needed. -/
theorem nearest_variation_sq (sub : O ⊆ S) (hx : x ∈ S) (hy : y ∈ S)
    (hp : p ∈ O) (hq : q ∈ O)
    (gap : ∀ z ∈ O, d x p ^ 2 + d p z ^ 2 ≤ d x z ^ 2)
    (near' : ∀ z ∈ O, d y q ≤ d y z) :
    d p q ^ 2 ≤ 4 * d x y * (d x p + d x y) :=
  h.variation_sq_of_le hx hy (sub hp) (sub hq) (gap q hq) (near' p hp)

/-- Every choice of nearest points converges in the pseudometric
when the targets converge to a point with the squared gap. -/
theorem tendsto_nearest_of_tendsto {I : Type*} {l : Filter I} {y q : I → X}
    (sub : O ⊆ S) (hx : x ∈ S) (hp : p ∈ O)
    (gap : ∀ z ∈ O, d x p ^ 2 + d p z ^ 2 ≤ d x z ^ 2)
    (ev : ∀ᶠ i in l, y i ∈ S ∧ q i ∈ O ∧ ∀ z ∈ O, d (y i) (q i) ≤ d (y i) z)
    (lim : Tendsto (fun i => d x (y i)) l (𝓝 0)) :
    Tendsto (fun i => d p (q i)) l (𝓝 0) := by
  have bound := ((lim.const_mul 4).mul (lim.const_add (d x p))).sqrt
  rw [mul_zero, zero_mul, Real.sqrt_zero] at bound
  refine squeeze_zero' (ev.mono fun _ hi => h.nonneg (sub hp) (sub hi.2.1)) ?_ bound
  filter_upwards [ev] with i hi
  exact Real.le_sqrt_of_sq_le
    (h.nearest_variation_sq sub hx hi.1 hp hi.2.1 gap hi.2.2)

end Kahler.PseudoMetricOn
