module

public import Kahler.ChainDistance
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-! # Edgewise control of maps out of a chain space

Control of a map on each edge implies the same control with respect to
the infimum, including the degenerate case L = 0.
-/
@[expose] public section
namespace Kahler.Chain

variable {X Y : Type*} [PseudoMetricSpace Y] {w : X → X → ℝ → Prop}
  {f : X → Y} {L : ℝ}

theorem map_bound (edge : ∀ x y r, 0 ≤ r → w x y r → dist (f x) (f y) ≤ L * r)
    {x y : X} {r : ℝ} (p : Chain w x y r) : dist (f x) (f y) ≤ L * r := by
  induction p with
  | refl x => rw [dist_self,mul_zero]
  | edge hr e => exact edge _ _ _ hr e
  | reverse _ ih => rw [dist_comm]; exact ih
  | append _ _ ih jh =>
    rw [mul_add]
    exact (dist_triangle _ _ _).trans (add_le_add ih jh)

theorem distance_map_le (link : Linked w) (hl : 0 ≤ L)
    (edge : ∀ x y r, 0 ≤ r → w x y r → dist (f x) (f y) ≤ L * r) (x y : X) :
    dist (f x) (f y) ≤ L * distance w x y := by
  refine (IsGLB.mul_left hl (link.isGLB x y)).2 ?_
  rintro _ ⟨r,p,rfl⟩
  exact map_bound edge p

end Kahler.Chain
