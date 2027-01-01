module

public import Kahler.MetricBallNorm
public import Kahler.CoverTrace
public import Kahler.Parabolic.SpatialDifferenceQuotient
public import Kahler.RealPrincipal

/-! # The forward trace from a local second derivative bound

The real principal symbol of the fixed background Laplacian contracts
the Hessian of the moving local potential. Its operator norm on the
closed unit balls gives a cost independent of the moving potential,
the choice of normal coordinates, and the Hölder exponent.
-/
@[expose] public section
noncomputable section
namespace Kahler
open Set Metric Filter ComplexHessian
open scoped Topology Matrix.Norms.Operator

/-- Recover the operator norm directly from ordered unit directions.
Only two derivatives at the point are needed. -/
theorem Spatial.Bound.second_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α K : ℝ} {U : Set E} {f : E → ℝ} {x : E}
    (h : Spatial.Bound α U K 2 f) (hx : U ∈ 𝓝 x) (hf : ContDiffAt ℝ 2 f x) :
    ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ K := by
  have hk := (abs_nonneg _).trans (h.zero.sup x (mem_of_mem_nhds hx))
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hk
  intro v hv
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hk
  intro w hw
  obtain ⟨g,d,b⟩ := h.2 w hw.le
  obtain ⟨G,D,B⟩ := b.2 v hv.le
  let L := ContinuousLinearMap.apply ℝ ℝ w
  have eq : L ∘ fderiv ℝ f =ᶠ[𝓝 x] g := by
    filter_upwards [hx, hf.eventually (by simp)] with z hz reg
    exact (((reg.differentiableAt (by norm_num)).hasFDerivAt.hasLineDerivAt w).unique (d z hz))
  have df := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have der := ((L.hasFDerivAt.comp x df.hasFDerivAt).hasLineDerivAt v).congr_of_eventuallyEq eq.symm
  have e : fderiv ℝ (fderiv ℝ f) x v w = G x := der.unique (D x (mem_of_mem_nhds hx))
  rw [e,Real.norm_eq_abs]
  exact B.zero.sup _ (mem_of_mem_nhds hx)

namespace ComplexCover
variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M}

/-- The forward trace is the real principal symbol of the background
Laplacian applied to the moving Hessian on any chart through the point. -/
theorem Potential.frame_trace_principal (b u : a.Potential)
    {i : κ} {z : ι → ℂ} (hz : z ∈ (a.e i).source) :
    ∑ j, (b.frame u (a.e i z)).a j =
      principalSymbol (b.metric i z) (fderiv ℝ (fderiv ℝ (u.v i)) z) := by
  have hf : ContDiffAt ℝ 2 (u.v i) z :=
    ((u.smooth i).contDiffAt ((a.e i).open_source.mem_nhds hz)).of_le (by norm_num)
  rw [principalSymbol_apply, ← gram_eq_fromRealSecond hf]
  exact (u.frame_T_swap b _).symm.trans (congrArg Complex.re (u.frame_T_chart b hz))

namespace UnitAtlas
variable [Finite κ] (w : a.UnitAtlas) (b : a.Potential)

local notation "Hess" => Schauder.Hess (ι → ℂ)
local instance : NormedAddCommGroup Hess := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ Hess := ContinuousLinearMap.toNormedSpace

include w

/-- Uniform norm of a fixed principal symbol on the inner chart balls. -/
theorem principal_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i, ∀ z ∈ closedBall 0 1, ‖principalSymbol (b.metric i z)‖ ≤ B := by
  have cost (i : κ) : ∃ C : ℝ, ∀ z ∈ closedBall 0 1, ‖principalSymbol (b.metric i z)‖ ≤ C := by
    have cont : ContinuousOn (fun z => principalSymbol (b.metric i z)) (closedBall 0 1) := by
      intro z hz
      have src := w.inside i hz
      have cg : ContinuousAt (b.metric i) z :=
        (contDiff_gram ComplexCoordinates.X ComplexCoordinates.Y (b.smooth_at src)
          (m := 0) (by norm_num)).continuousAt
      exact ((principalSymbol_contDiffAt (b.positive i _ src)).continuousAt.comp
        (f := b.metric i) cg).continuousWithinAt
    exact (isCompact_closedBall _ _).exists_bound_of_continuousOn cont
  choose C hC using cost
  obtain ⟨B,cap⟩ := (finite_range C).bddAbove
  exact ⟨max 0 B, le_max_left _ _, fun i z hz =>
    (hC i z hz).trans ((cap (mem_range_self i)).trans (le_max_right 0 B))⟩

/-- One background constant controls the forward trace for every
exponent and every moving metric, including changes of Kähler class. -/
theorem frame_trace_cost :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {α K : ℝ}, ∀ u : a.Potential,
      (∀ i, Spatial.Bound α (ball 0 1) K 2 (u.v i)) →
      ∀ x, ∑ j, (b.frame u x).a j ≤ C * K := by
  obtain ⟨C,hC,cap⟩ := w.principal_bound b
  refine ⟨C,hC,fun {α K} u h x => ?_⟩
  obtain ⟨i,z,hz,rfl⟩ := w.cover x
  have src := w.inside i (ball_subset_closedBall hz)
  have hf : ContDiffAt ℝ 2 (u.v i) z :=
    ((u.smooth i).contDiffAt ((a.e i).open_source.mem_nhds src)).of_le (by norm_num)
  let D := fderiv ℝ (fderiv ℝ (u.v i)) z
  rw [b.frame_trace_principal u src]
  have cb := cap i z (ball_subset_closedBall hz)
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  exact ((principalSymbol (b.metric i z)).le_opNorm D).trans
    (mul_le_mul cb ((h i).second_norm (isOpen_ball.mem_nhds hz) hf) (norm_nonneg _) hC)

/-- Version for a two-ball estimate. The unit balls alone need to
cover the manifold, and derivatives are evaluated only there. -/
theorem frame_trace_bound (α K : ℝ) :
    ∃ S : ℝ, ∀ u : a.Potential, (∀ i, Spatial.Bound α (ball 0 2) K 2 (u.v i)) →
      ∀ x, ∑ j, (b.frame u x).a j ≤ S := by
  obtain ⟨C,_,bound⟩ := w.frame_trace_cost b
  exact ⟨C * K, fun u h => bound u fun i =>
    (h i).mono (ball_subset_ball one_lt_two.le) le_rfl⟩

end UnitAtlas
end ComplexCover
end Kahler
