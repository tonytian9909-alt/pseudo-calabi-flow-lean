module

public import Kahler.JointPath
public import Kahler.SpatialOfJoint
import Kahler.SmoothOrbit

/-! # Time-independent linear operators on smooth spatial paths

Joint regularity in the scalar charts gives smoothness in the strong
space. Evaluation commutes with each strong time derivative, including
the one-sided derivatives at the ends of the interval. This lets us
test spatial preservation separately on each time derivative.
-/
@[expose] public section
namespace Kahler.ComplexCover.Coordinates
open Little Set
open scoped ContDiff

variable {I κ X E F : Type*} [Fintype I] [Fintype κ] [MetricSpace X] [CompactSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {a : ComplexCover I κ X} {ι : E →L[ℝ] F} {r : Realization X F}
  (c : a.Coordinates ι r) (lip : ∀ i, ChartBiLip (a.e i)) {l b : ℝ} (lt : l < b)

include c lip lt

/-- Each strong time derivative still has jointly smooth scalar charts. -/
theorem joint_iteratedDerivWithin {u : ℝ → E}
    (reg : ∀ i, ContDiffOn ℝ ∞ (fun z : ℝ × (I → ℂ) => r.ev (a.e i z.2) (ι (u z.1)))
      (Icc l b ×ˢ (a.e i).source)) (m : ℕ) :
    ∀ i, ContDiffOn ℝ ∞ (fun z : ℝ × (I → ℂ) =>
      r.ev (a.e i z.2) (ι (iteratedDerivWithin m u (Icc l b) z.1)))
      (Icc l b ×ˢ (a.e i).source) := by
  induction m with
  | zero => simpa only [iteratedDerivWithin_zero] using reg
  | succ m ih =>
    let v := iteratedDerivWithin m u (Icc l b)
    have strong := c.smooth_joint lip (convex_Icc _ _) (uniqueDiffOn_Icc lt) v ih
    have time := joint_time_derivative (a := a) (U := fun t x => r.ev x (ι (v t))) lt ih
    intro i
    rw [iteratedDerivWithin_succ]
    refine (time i).congr fun z hz => ?_
    have d := (strong.differentiableOn (by simp) z.1 hz.1).hasDerivWithinAt
    let ev := (r.ev (a.e i z.2)).comp ι
    exact ((ev.hasFDerivAt.comp_hasDerivWithinAt z.1 d).derivWithin
      (uniqueDiffOn_Icc lt _ hz.1)).symm

/-- A bounded linear operator preserving spatial regularity on continuous
strong paths preserves joint smoothness on the entire closed interval. -/
theorem joint_operator (R : E →L[ℝ] E)
    (preserve : ∀ v : ℝ → E, ContinuousOn v (Icc l b) →
      a.SpatiallySmoothOn (fun t x => r.ev x (ι (v t))) (Icc l b) →
      a.SpatiallySmoothOn (fun t x => r.ev x (ι (R (v t)))) (Icc l b))
    {u : ℝ → E}
    (reg : ∀ i, ContDiffOn ℝ ∞ (fun z : ℝ × (I → ℂ) => r.ev (a.e i z.2) (ι (u z.1)))
      (Icc l b ×ˢ (a.e i).source)) (i : κ) :
    ContDiffOn ℝ ∞ (fun z : ℝ × (I → ℂ) => r.ev (a.e i z.2) (ι (R (u z.1))))
      (Icc l b ×ˢ (a.e i).source) := by
  let v (m : ℕ) := iteratedDerivWithin m u (Icc l b)
  have strong := c.smooth_joint lip (convex_Icc _ _) (uniqueDiffOn_Icc lt) u reg
  have diff (m : ℕ) : DifferentiableOn ℝ (v m) (Icc l b) :=
    strong.differentiableOn_iteratedDerivWithin (by simp) (uniqueDiffOn_Icc lt)
  let w (m : ℕ) (t : ℝ) (y : I → ℂ) := r.ev (a.e i y) (ι (R (v m t)))
  have space (m : ℕ) : SmoothPathGerms (w m) (Icc l b) (a.e i).source :=
    preserve (v m) (diff m).continuousOn
      (spatiallySmoothOn_of_joint lt (c.joint_iteratedDerivWithin lip lt reg m)) i
  have time (m : ℕ) (y : I → ℂ) (_ : y ∈ (a.e i).source) (t : ℝ) (ht : t ∈ Icc l b) :
      HasDerivWithinAt (fun s => w m s y) (w (m+1) t y) (Icc l b) t := by
    have d : HasDerivWithinAt (v m) (v (m+1) t) (Icc l b) t := by
      rw [show v (m+1) = derivWithin (v m) (Icc l b) from iteratedDerivWithin_succ]
      exact (diff m t ht).hasDerivWithinAt
    exact ((r.ev (a.e i y)).comp (ι.comp R)).hasFDerivAt.comp_hasDerivWithinAt t d
  change ContDiffOn ℝ ∞ (Function.uncurry fun t y => r.ev (a.e i y) (ι (R (u t))))
    (Icc l b ×ˢ (a.e i).source)
  simpa only [w, v, iteratedDerivWithin_zero] using
    contDiffOn_uncurry_of_time_derivatives lt (a.e i).open_source space time

end Kahler.ComplexCover.Coordinates
