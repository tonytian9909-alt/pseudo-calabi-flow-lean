module

public import Kahler.ChartSpeed
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-! # Velocity and speed across overlapping charts

Only the part of the curve close to the parameter in question has to
lie in the overlap. Derivatives within a parameter set allow endpoints.
-/

@[expose] public section
namespace Kahler.ComplexCover
open Filter
open scoped Topology

variable {ι κ X : Type*} [Fintype ι] [TopologicalSpace X] {a : ComplexCover ι κ X}
  {γ : ℝ → X} {s : Set ℝ} {t : ℝ} {i j : κ} {v : ι → ℂ}

/-- The transition differential transports the coordinate velocity. -/
theorem curve_deriv_transition (ht : t ∈ s)
    (hi : γ t ∈ (a.e i).target) (hj : γ t ∈ (a.e j).target)
    (hc : ContinuousWithinAt γ s t) (hd : HasDerivWithinAt ((a.e i).symm ∘ γ) v s t) :
    HasDerivWithinAt ((a.e j).symm ∘ γ)
      (fderiv ℝ (a.tr i j) ((a.e i).symm (γ t)) v) s t := by
  have hj' : a.e i ((a.e i).symm (γ t)) ∈ (a.e j).target := by
    rwa [(a.e i).right_inv hi]
  have diff : DifferentiableAt ℝ (a.tr i j) (((a.e i).symm ∘ γ) t) :=
    ((a.transition i j _ ((a.e i).map_target hi) hj').restrict_scalars ℝ).differentiableAt
      (by decide)
  refine (diff.hasFDerivAt.comp_hasDerivWithinAt t hd).congr_of_eventuallyEq_of_mem ?_ ht
  filter_upwards [hc.tendsto ((a.e i).open_target.mem_nhds hi)] with u hu
  exact congrArg (a.e j).symm ((a.e i).right_inv hu).symm

variable [DecidableEq ι]

/-- The norm of the real velocity is independent of the chosen chart. -/
theorem Potential.speed_curve_transition (k : a.Potential) (ht : t ∈ s)
    (uniq : UniqueDiffWithinAt ℝ s t) (hi : γ t ∈ (a.e i).target) (hj : γ t ∈ (a.e j).target)
    (hc : ContinuousWithinAt γ s t) (hd : HasDerivWithinAt ((a.e i).symm ∘ γ) v s t) :
    k.speed i ((a.e i).symm (γ t)) v =
      k.speed j ((a.e j).symm (γ t)) (derivWithin ((a.e j).symm ∘ γ) s t) := by
  have hj' : a.e i ((a.e i).symm (γ t)) ∈ (a.e j).target := by
    rwa [(a.e i).right_inv hi]
  rw [(curve_deriv_transition ht hi hj hc hd).derivWithin uniq,
    k.speed_transition ((a.e i).map_target hi) hj' v]
  exact congrArg (fun y => k.speed j y _) (congrArg (a.e j).symm ((a.e i).right_inv hi))

end Kahler.ComplexCover
