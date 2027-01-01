module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Normed.Operator.Basic

/-! # Differentiating the action of a moving linear operator

Only the orbit of the fixed vector f(r) needs a derivative. The other
term uses continuity of evaluation at the limiting slope. In particular,
the operator family need not be differentiable in the operator norm.
-/
@[expose] public section
namespace Kahler
open Filter
open scoped Topology

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {f : ℝ → F} {r : ℝ} {I : Set ℝ}

/-- The parameter can follow any continuous path. Both derivatives may be
one-sided, and the domain and codomain of the operators may differ. -/
theorem hasDerivWithinAt_moving_path {P : Type*} [TopologicalSpace P]
    {B : P → F →L[ℝ] G} {p : ℝ → P} {v : F} {w : G}
    (hp : ContinuousWithinAt p I r)
    (c : ContinuousAt (fun z : P × F => B z.1 z.2) (p r, v))
    (df : HasDerivWithinAt f v I r)
    (d : HasDerivWithinAt (fun s => B (p s) (f r)) w I r) :
    HasDerivWithinAt (fun s => B (p s) (f s)) (w + B (p r) v) I r := by
  have h := (hp.mono (Set.sdiff_subset (s := I) (t := {r}))).tendsto
  have moving := c.tendsto.comp (h.prodMk_nhds (hasDerivWithinAt_iff_tendsto_slope.mp df))
  refine hasDerivWithinAt_iff_tendsto_slope.mpr
    (((hasDerivWithinAt_iff_tendsto_slope.mp d).add moving).congr ?_)
  intro s
  simp only [Function.comp_apply, slope_def_module, map_smul, map_sub, ← smul_add]
  rw [add_comm, sub_add_sub_cancel]

theorem hasDerivWithinAt_moving {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {B : W → F →L[ℝ] F} {a : W} {v w : F}
    (c : ContinuousAt (fun z : W × F => B z.1 z.2) (r • a, v))
    (df : HasDerivWithinAt f v I r) (d : HasDerivAt (fun s : ℝ => B (s • a) (f r)) w r) :
    HasDerivWithinAt (fun s : ℝ => B (s • a) (f s)) (w + B (r • a) v) I r :=
  hasDerivWithinAt_moving_path (p := fun s : ℝ => s • a)
    (continuousWithinAt_id.smul continuousWithinAt_const) c df d.hasDerivWithinAt

end Kahler
