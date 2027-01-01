module

public import LCMA.BackgroundComparison
import Mathlib.Tactic.Linarith

/-! # Extending a local barrier for the logarithmic and Hessian tests

The extension is globally C². Only its germ on the requested ball needs
to be smooth. The radius can be chosen after the Hessian constant.
-/
@[expose] public section
namespace LCMA
open Kahler ComplexCover Set Filter
open scoped Topology

variable {ι κ X H : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X] [CompactSpace X]
  {a : ComplexCover ι κ X} {b : a.Potential} {p : H → b.SameClass} {d : Family H X}
  {B : ℝ} {δ : H → ℝ → X → X → ℝ}

/-- Only the upper scale decreases. The center value and Hessian bound
are unchanged by the extension. -/
theorem FixedBarriers.extend (fixed : FixedBarriers d p B δ)
    (cmp : DistanceComparison d B δ) :
    ∃ L : ℝ, 0 < L ∧ ∀ R : ℝ, 0 < R → ∃ T : ℝ, 0 < T ∧ T ≤ 1 ∧
      ∀ h, (∀ x, |d.F h x| ≤ B) → (p h).val.Smooth →
      ∀ r, 0 < r → r ≤ T → ∀ x, ∃ v : X → ℝ, a.Twice v ∧ v x ≤ L ∧
        ∀ y, δ h r x y < R → a.SmoothAt v y ∧ 0 ≤ v y ∧ δ h r x y ≤ v y ∧
          (p h).val.HessianUpperAt v (L/r) y := by
  obtain ⟨L,U,S,hl,hu,hs,make⟩ := fixed
  refine ⟨L,hl,?_⟩
  intro R hr
  obtain ⟨T,ht,hi,sub⟩ := cmp.localize (half_pos hu) hr
  refine ⟨min T S,lt_min ht hs,(min_le_left _ _).trans hi,?_⟩
  intro h hf sm r hp rt x
  have ri := rt.trans ((min_le_left _ _).trans hi)
  obtain ⟨v,tw,center,bound⟩ := make h hf r hp (rt.trans (min_le_right _ _)) x
  have ct : Continuous (dist x) := continuous_const.dist continuous_id
  obtain ⟨g,reg,eq⟩ := a.local_extension (isOpen_lt ct (continuous_const (y := U)))
    (isClosed_le ct (continuous_const (y := U/2)))
    (fun _ hy => lt_of_le_of_lt hy (half_lt_self hu)) tw
  have diag := (cmp.metric h hf).diag r hp ri x
  refine ⟨g,reg,(eq x (by simp [(half_pos hu).le])).eq_of_nhds.trans_le center,?_⟩
  intro y hy
  have near : dist x y < U/2 := sub h hf r hp (rt.trans (min_le_left _ _)) x hy
  obtain ⟨low,upper,smooth⟩ := bound y (near.trans (half_lt_self hu))
  have le := low.trans_eq (eq y near.le).eq_of_nhds.symm
  have nn : 0 ≤ δ h r x y := by
    have tri := (cmp.metric h hf).triangle r hp ri x y x
    rw [diag,(cmp.metric h hf).symm r hp ri y x] at tri
    linarith only [tri]
  refine ⟨?_,nn.trans le,le,upper.congr (eq y near.le)⟩
  intro i z hz ez
  have t : Tendsto (a.e i) (𝓝 z) (𝓝 y) := ez ▸ ((a.e i).continuousAt hz).tendsto
  exact (smooth sm i z hz ez).congr_of_eventuallyEq ((eq y near.le).comp_tendsto t)

end LCMA
