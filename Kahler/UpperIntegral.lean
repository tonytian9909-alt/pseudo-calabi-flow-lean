module

public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! # Upper semicontinuity of dominated parameter integrals

At a fixed parameter x, replace the integrand at y by the maximum of
its values at x and y. This majorant is continuous at x in the parameter
and retains the integrable bound. Its integral touches the original one
at x, giving the upper semicontinuity conclusion.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Filter Real
open scoped Topology

theorem upperSemicontinuous_integral {X Y : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] [MeasurableSpace Y] {μ : Measure Y}
    {F : X → Y → ℝ} {g : Y → ℝ}
    (usc : ∀ y, UpperSemicontinuous (fun x => F x y)) (meas : ∀ x, Measurable (F x))
    (bd : ∀ x y, |F x y| ≤ g y) (integ : Integrable g μ) :
    UpperSemicontinuous (fun x => ∫ y, F x y ∂μ) := by
  intro x b hb
  let G (z : X) (y : Y) := max (F x y) (F z y)
  have gm (z : X) : Measurable (G z) := (meas x).max (meas z)
  have bound (z : X) (y : Y) : ‖G z y‖ ≤ g y := by
    rw [norm_eq_abs,abs_le]
    obtain ⟨lo,hi⟩ := abs_le.mp (bd x y)
    exact ⟨lo.trans (le_max_left _ _),max_le hi (abs_le.mp (bd z y)).2⟩
  have gc (y : Y) : ContinuousAt (fun z => G z y) x := by
    rw [ContinuousAt,tendsto_order]
    simp only [G,max_self]
    refine ⟨fun _ h => Eventually.of_forall fun _ => h.trans_le (le_max_left _ _),?_⟩
    exact fun a ha => ((usc y) x a ha).mono fun _ h => max_lt ha h
  have c : ContinuousAt (fun z => ∫ y, G z y ∂μ) x :=
    continuousAt_of_dominated (Eventually.of_forall fun z => (gm z).aestronglyMeasurable)
      (Eventually.of_forall fun z => ae_of_all _ (bound z)) integ (ae_of_all _ gc)
  have top : (∫ y, G x y ∂μ) < b := by simpa only [G,max_self] using hb
  filter_upwards [c.tendsto.eventually (gt_mem_nhds top)] with z hz
  have fi := integ.mono' (meas z).aestronglyMeasurable (ae_of_all μ (fun y => by
    rw [norm_eq_abs]; exact bd z y))
  have gi := integ.mono' (gm z).aestronglyMeasurable (ae_of_all μ (bound z))
  exact (integral_mono fi gi (fun _ => le_max_right _ _)).trans_lt hz

/-- Upper semicontinuity of a circle mean in its centre. The radius
and the direction are fixed. No measure on the ambient space is used. -/
theorem upperSemicontinuous_circleAverage {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {u : E → ℝ} {C : ℝ} (usc : UpperSemicontinuous u)
    (bd : ∀ x, |u x| ≤ C) (v : E) (r : ℝ) :
    UpperSemicontinuous (fun x => circleAverage (fun z : ℂ => u (x + z • v)) 0 r) := by
  let F (x : E) (θ : ℝ) := u (x + circleMap 0 r θ • v)
  have sc : UpperSemicontinuous (fun x => ∫ θ in Set.Ioc 0 (2*π), F x θ) :=
    upperSemicontinuous_integral (F := F) (g := fun _ => C)
      (fun _ => usc.comp (continuous_id.add continuous_const))
      (fun x => (usc.comp (continuous_const (y := x) |>.add
        ((continuous_circleMap 0 r).smul continuous_const))).measurable)
      (fun _ _ => bd _) (integrable_const C)
  simp only [circleAverage_def,intervalIntegral.integral_of_le two_pi_pos.le,smul_eq_mul]
  exact (continuous_const (y := (2*π)⁻¹) |>.mul continuous_id).comp_upperSemicontinuous sc
    (fun _ _ h => mul_le_mul_of_nonneg_left h (inv_pos.mpr two_pi_pos).le)

end Kahler
