module

public import Kahler.LocalExtension
public import Kahler.CoverLog

/-! # Exponential lower bounds for the complex Laplacian

Only the germ of the exponent matters. The gradient square in the
complex chain rule is nonnegative, so an upper Hessian bound suffices.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open Filter
open scoped Topology

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι]

/-- Trace the Hessian bound in its own metric. No sign assumption on L is needed. -/
theorem HessianUpperAt.exp_neg_of_twice [TopologicalSpace X] {a : ComplexCover ι κ X}
    {u : a.Potential} {v : X → ℝ} {L : ℝ} {x : X} (h : u.HessianUpperAt v L x)
    (reg : a.Twice v) :
    -((Fintype.card ι : ℝ) * L) * Real.exp (-v x) ≤
      u.laplacian (fun y => Real.exp (-v y)) x := by
  have tr := h.laplacian u
  rw [← u.frame_T_re u, u.frame_T_self, mul_comm] at tr
  have neg : u.laplacian (fun y => -v y) x = -u.laplacian v x := by
    simpa only [neg_one_mul, zero_mul, add_zero] using! u.laplacian_linear reg reg (-1) 0 x
  have dn : a.Twice (fun y => -v y) := fun i => (reg i).neg
  rw [u.laplacian_exp dn, neg, mul_comm]
  exact mul_le_mul_of_nonneg_left ((neg_le_neg tr).trans (le_add_of_nonneg_right
    (sq_nonneg _))) (Real.exp_pos _).le

/-- Local version on an open set. The extension need only agree near x. -/
theorem HessianUpperAt.exp_neg [MetricSpace X] [CompactSpace X] {a : ComplexCover ι κ X}
    {u : a.Potential} {v : X → ℝ} {L : ℝ} {x : X} {U : Set X}
    (h : u.HessianUpperAt v L x) (reg : a.TwiceOn U v) (op : IsOpen U) (hx : x ∈ U) :
    -((Fintype.card ι : ℝ) * L) * Real.exp (-v x) ≤
      u.laplacian (fun y => Real.exp (-v y)) x := by
  obtain ⟨g, dg, germ⟩ := a.local_extension op isClosed_singleton
    (Set.singleton_subset_iff.mpr hx) reg
  have e : g =ᶠ[𝓝 x] v := germ x rfl
  have eq : (fun y => Real.exp (-g y)) =ᶠ[𝓝 x] (fun y => Real.exp (-v y)) :=
    e.mono fun _ ey => congrArg (fun t => Real.exp (-t)) ey
  rw [← u.laplacian_congr eq, ← e.eq_of_nhds]
  exact (h.congr e).exp_neg_of_twice dg

end Kahler.ComplexCover.Potential
