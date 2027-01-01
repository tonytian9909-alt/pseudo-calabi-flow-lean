module

public import Mathlib.Topology.Semicontinuity.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Choose

/-! # Strictly decreasing approximation of an upper semicontinuous function

A one-step construction fits a shifted approximant below a continuous
upper barrier. A local upper bound on shrinking balls controls the limit,
so no uniform convergence of the approximants is assumed.
-/
@[expose] public section
namespace Kahler
open Filter Metric Set
open scoped Topology

variable {E : Type*} [PseudoMetricSpace E] {u : E → ℝ}

/-- Local control from above and a pointwise lower bound identify the
limit. The upper semicontinuity hypothesis is needed at this point only. -/
theorem tendsto_of_ball_upper {x : E} {ι : Type*} {l : Filter ι} {f ε : ι → ℝ}
    (usc : UpperSemicontinuousAt u x) (lim : Tendsto ε l (𝓝 0))
    (low : ∀ i, u x ≤ f i)
    (high : ∀ i a, (∀ y ∈ closedBall x (ε i), u y ≤ a) → f i ≤ a + ε i) :
    Tendsto f l (𝓝 (u x)) := by
  refine tendsto_order.mpr ⟨fun _ ha => Eventually.of_forall fun i => ha.trans_le (low i),?_⟩
  intro b hb
  obtain ⟨a,ha,ab⟩ := exists_between hb
  obtain ⟨r,hr,near⟩ := Metric.eventually_nhds_iff_ball.mp (usc a ha)
  filter_upwards [lim.eventually (gt_mem_nhds hr),
    lim.eventually (gt_mem_nhds (sub_pos.mpr ab))] with i radial small
  exact (high i a (fun y hy => (near y (closedBall_subset_ball radial hy)).le)).trans_lt
    (add_lt_of_lt_sub_left small)

/-- All members of one sequence belong to A before the scalar shift.
The shift can preserve the operator of interest without preserving A. -/
theorem decreasing_approximation {K : Set E} {A : (E → ℝ) → Prop}
    (usc : UpperSemicontinuous u) (bd : ∀ x, u x ≤ 1)
    (cont : ∀ f, A f → Continuous f)
    (approx : ∀ h : E → ℝ, Continuous h → (∀ x ∈ K, u x < h x) →
      ∀ ε : ℝ, 0 < ε → ∃ g : E → ℝ, ∃ d : ℝ, A g ∧
        (∀ x ∈ K, u x < g x + d ∧ g x + d < h x ∧
          ∀ a : ℝ, (∀ y ∈ closedBall x ε, u y ≤ a) → g x + d ≤ a + ε)) :
    ∃ g : ℕ → E → ℝ, ∃ d : ℕ → ℝ, (∀ j, A (g j)) ∧
      ∀ x ∈ K, StrictAnti (fun j => g j x + d j) ∧
        Tendsto (fun j => g j x + d j) atTop (𝓝 (u x)) := by
  let H := {h : E → ℝ // Continuous h ∧ ∀ x ∈ K, u x < h x}
  let ε (n : ℕ) := 1 / ((n : ℝ) + 1)
  have lim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose g d ok step using fun (j : ℕ) (h : H) =>
    approx h.val h.property.1 h.property.2 (ε j) Nat.one_div_pos_of_nat
  let next (j : ℕ) (h : H) : H :=
    ⟨fun x => g j h x + d j h, (cont _ (ok j h)).add continuous_const,
      fun x hx => (step j h x hx).1⟩
  let start : H := ⟨fun _ => 2, continuous_const, fun x _ => (bd x).trans_lt one_lt_two⟩
  let barrier : ℕ → H := Nat.rec start next
  refine ⟨fun j => g j (barrier j),fun j => d j (barrier j),fun j => ok j (barrier j),?_⟩
  intro x hx
  refine ⟨strictAnti_nat_of_succ_lt fun j => (step (j+1) (barrier (j+1)) x hx).2.1,?_⟩
  exact tendsto_of_ball_upper (usc x) lim (fun j => (step j (barrier j) x hx).1.le)
    (fun j => (step j (barrier j) x hx).2.2)

end Kahler
