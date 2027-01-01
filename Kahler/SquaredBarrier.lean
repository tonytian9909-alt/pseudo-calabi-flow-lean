module

public import Kahler.DistanceTests
public import Kahler.CoverResolvent
import Kahler.VolumeStability
import Kahler.CoverShift
import Kahler.Heat.HeatLinearity
import Mathlib.Tactic.Ring

/-! # A quadratic barrier with a uniform trace majorant

The coefficients come from a finite family of background tests. This
construction does not differentiate the background distance.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open Set

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X] [CompactSpace X]
  {a : ComplexCover ι κ X} (b : a.Potential)

theorem abs_laplacian_le_trace {u : X → ℝ} (hu : a.Twice u) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (g : a.Potential) (y : X),
      |g.laplacian u y| ≤ B * Wedge.trace (b.frame g y).w :=
  b.abs_formTrace_le_trace (Form.hess u hu)

/-- The center only enters through the bounded scalar f(x). -/
theorem abs_laplacian_sq_sub (f : a.Test) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : X) (g : a.Potential) (y : X),
      |g.laplacian (fun z => (f.val x - f.val z)^2) y| ≤ C * Wedge.trace (b.frame g y).w := by
  have reg : a.Twice f.val := f.property
  have sq : a.Twice (fun z => (f.val z)^2) := fun i => (reg i).pow 2
  obtain ⟨A, ha, h⟩ := b.abs_laplacian_le_trace reg
  obtain ⟨B, hb, k⟩ := b.abs_laplacian_le_trace sq
  let F : C(X, ℝ) := ⟨f.val, a.continuous_val f⟩
  refine ⟨B + 2 * ‖F‖ * A, by positivity, ?_⟩
  intro x g y
  have id : (fun z => (f.val x - f.val z)^2) =
      (fun z => (1 * (f.val z)^2 + -(2 * f.val x) * f.val z) - (-(f.val x)^2)) := by
    funext z
    ring
  rw [id, g.laplacian_sub_const, g.laplacian_linear sq reg, one_mul,
    add_mul, mul_assoc (2 * ‖F‖)]
  refine (abs_add_le _ _).trans (add_le_add (k g y) ?_)
  rw [abs_mul, abs_neg, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (F.norm_coe_le_norm x) zero_le_two)
    (h g y) (abs_nonneg _) (by positivity)

theorem sum_sq_sub_trace (s : Finset a.Test) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : X,
      let u := fun z => ∑ f ∈ s, (f.val x - f.val z)^2
      a.Twice u ∧ ∀ (g : a.Potential) y, |g.laplacian u y| ≤ C * Wedge.trace (b.frame g y).w := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, le_rfl, fun x => ?_⟩
    simp only [Finset.sum_empty, zero_mul]
    exact ⟨fun i => contDiffOn_const, fun g y => by simp [g.laplacian_const]⟩
  | @insert f s hf ih =>
    obtain ⟨C, hc, cap⟩ := ih
    obtain ⟨B, hb, bound⟩ := b.abs_laplacian_sq_sub f
    refine ⟨B+C, add_nonneg hb hc, fun x => ?_⟩
    simp only [Finset.sum_insert hf]
    have reg : a.Twice (fun z => (f.val x - f.val z)^2) :=
      fun i => (contDiffOn_const.sub (f.property i)).pow 2
    obtain ⟨hs, he⟩ := cap x
    refine ⟨fun i => (reg i).add (hs i), fun g y => ?_⟩
    have e := g.laplacian_linear reg hs 1 1 y
    simp only [one_mul] at e
    rw [e, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (bound x g y) (he g y))

variable {b} in
/-- The same constant works for every center and every metric used
to contract the complex Hessian, including metrics in other classes. -/
theorem BackgroundDistance.squared_barrier (base : b.BackgroundDistance) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : X, ∃ v : a.Test, v.val x = 0 ∧
      (∀ y, dist x y ^ 2 ≤ v.val y) ∧
      ∀ (g : a.Potential) y, |g.laplacian v.val y| ≤ C * Wedge.trace (b.frame g y).w := by
  obtain ⟨s, hs⟩ := base.distance_sq_le_tests
  obtain ⟨C, hc, cap⟩ := b.sum_sq_sub_trace s
  refine ⟨C, hc, fun x => ?_⟩
  obtain ⟨reg, le⟩ := cap x
  exact ⟨⟨_, reg⟩, by simp, hs x, le⟩

end Kahler.ComplexCover.Potential
