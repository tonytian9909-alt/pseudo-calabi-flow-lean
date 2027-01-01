module

public import Kahler.GradientAction
import Mathlib.Tactic.Ring

/-! # Limits of gradient actions with a varying metric

Convergence in the moving Dirichlet seminorm preserves the normalization
and the pairing against each fixed gradient field. The hypotheses on the
metrics concern only integrals of fixed tests and the mixed trace.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MeasureTheory Filter
open scoped Topology

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} [Fintype κ] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [Nonempty M]
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

theorem pairing_sub (b : a.Potential) {u v y : M → ℝ} (hu : a.Twice u)
    (hv : a.Twice v) (hy : a.Twice y) :
    b.pairing ν u (v - y) = b.pairing ν u v - b.pairing ν u y := by
  simpa only [one_mul, neg_one_mul, ← sub_eq_add_neg, Pi.sub_def] using
    b.pairing_linear ν hu hv hy 1 (-1)

variable {A : Type*} {l : Filter A} {g : A → a.Potential} {v : A → a.Test4} {y : a.Test4}

private theorem tendsto_of_sq_bound {p q : A → ℝ} (hq : Tendsto q l (𝓝 0))
    (h : ∀ i, p i ^ 2 ≤ q i) : Tendsto p l (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero]
  have hz := hq.sqrt
  rw [Real.sqrt_zero] at hz
  exact squeeze_zero (fun _ => norm_nonneg _) (fun i => by
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (h i)) hz

include w in
/-- The limit test need not be chosen with a particular additive constant. -/
theorem dirichlet_limit_of_unit
    (unit : ∀ i, (g i).dirichlet ν (v i).val = 1)
    (close : Tendsto (fun i => (g i).dirichlet ν ((v i).val - y.val)) l (𝓝 0)) :
    Tendsto (fun i => (g i).dirichlet ν y.val) l (𝓝 1) := by
  have cross : Tendsto (fun i => (g i).pairing ν (v i).val ((v i).val - y.val)) l (𝓝 0) := by
    apply tendsto_of_sq_bound close
    intro i
    have sq := (g i).pairing_sq_le w ν (Test4.twice (v i)) (Test4.twice (v i - y))
    rw [unit, one_mul] at sq
    exact sq
  have lim := ((tendsto_const_nhds (x := (1 : ℝ))).sub (cross.const_mul 2)).add close
  rw [mul_zero, sub_zero, add_zero] at lim
  refine lim.congr fun i => ?_
  have hv := Test4.twice (v i)
  have hy := Test4.twice y
  have hd : a.Twice ((v i).val - y.val) := Test4.twice (v i - y)
  rw [← (g i).pairing_self w ν hd, (g i).pairing_sub ν hd hv hy,
    (g i).pairing_comm w ν hd hv, (g i).pairing_comm w ν hd hy,
    (g i).pairing_sub ν hv hv hy, (g i).pairing_sub ν hy hv hy, (g i).pairing_comm w ν hy hv,
    (g i).pairing_self w ν hv, (g i).pairing_self w ν hy, unit]
  ring

theorem integratedAction_limit (k : a.Potential) (u : a.Test4) {B L : ℝ}
    (trace : Tendsto (fun i => ∫ x, k.gradEnergy u.val x * Wedge.trace ((g i).frame k x).w
      ∂(g i).probability ν) l (𝓝 B))
    (fixed : Tendsto (fun i => k.integratedAction ν (g i) u.val y.val) l (𝓝 L))
    (close : Tendsto (fun i => (g i).dirichlet ν ((v i).val - y.val)) l (𝓝 0)) :
    Tendsto (fun i => k.integratedAction ν (g i) u.val (v i).val) l (𝓝 L) := by
  have product := trace.mul close
  rw [mul_zero] at product
  have diff : Tendsto (fun i => k.integratedAction ν (g i) u.val ((v i).val - y.val)) l (𝓝 0) :=
    tendsto_of_sq_bound product fun i =>
      k.integratedAction_sq_le ν (g i) (Test4.twice u) (Test4.twice (v i - y))
  have result := diff.add fixed
  rw [zero_add] at result
  exact result.congr fun i => by
    rw [k.integratedAction_sub ν _ (Test4.twice u) (Test4.twice (v i)) (Test4.twice y),
      sub_add_cancel]

end Kahler.ComplexCover.Potential
