module

public import Kahler.Pluripotential.CapacityPSH
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Semicontinuity.Basic

/-! # Affine changes of bounded plurisubharmonic tests

Restrict the upper semicontinuous function to the parametrized circle
before using measurability. This avoids any regularity assumption on
its extension outside the domain.
-/
@[expose] public section
namespace Kahler.InverseCapacity
open Set Metric Real MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {Ω : Set E} {v : Ω → ℝ} {C s : ℝ}

/-- The angular integral is genuine for a bounded upper semicontinuous
function. Only the circle itself needs to lie in the domain. -/
theorem circleIntegrable_extension (usc : UpperSemicontinuous v)
    (bd : ∀ x, |v x| ≤ C) {x w : E} {r : ℝ}
    (edge : ∀ z ∈ sphere (0 : ℂ) |r|, x + z • w ∈ Ω) :
    CircleIntegrable (fun z : ℂ => extension Ω v (x + z • w)) 0 r := by
  let a : ℝ → Ω := fun t => ⟨x + circleMap 0 r t • w, edge _ (circleMap_mem_sphere' 0 r t)⟩
  have ca : Continuous a :=
    (continuous_const.add ((continuous_circleMap 0 r).smul continuous_const)).subtype_mk _
  have eq : (fun t => extension Ω v (x + circleMap 0 r t • w)) = v ∘ a :=
    funext fun t => extension_coe (a t)
  rw [CircleIntegrable, eq, intervalIntegrable_iff_integrableOn_Ioc_of_le two_pi_pos.le]
  exact (integrable_const C).mono' (usc.comp ca).measurable.aestronglyMeasurable
    (ae_of_all _ fun t => by rw [norm_eq_abs]; exact bd (a t))

/-- A nonnegative slope preserves submeans, including the constant case.
The two extensions agree under the affine change only inside the domain. -/
theorem psh.const_mul_add (h : psh Ω v) (bd : ∀ x, |v x| ≤ C)
    (hs : 0 ≤ s) (d : ℝ) : psh Ω (fun x => s * v x + d) := by
  have cont : Continuous (fun t : ℝ => s * t + d) :=
    (continuous_const.mul continuous_id).add continuous_const
  have mono : Monotone (fun t : ℝ => s * t + d) :=
    fun _ _ ht => add_le_add_left (mul_le_mul_of_nonneg_left ht hs) d
  refine ⟨cont.comp_upperSemicontinuous h.1 mono,?_⟩
  have eq : EqOn (fun y => s * extension Ω v y + d)
      (extension Ω (fun x => s * v x + d)) Ω := by
    intro y hy
    simp only [extension_of_mem hy]
  refine CircleSubmeanOn.congr ?_ eq
  intro x w r hr inside
  have hi := circleIntegrable_extension (x := x) (w := w) (r := r) h.1 bd (by
    rw [abs_of_pos hr]
    exact fun z hz => inside z (sphere_subset_closedBall hz))
  change _ ≤ circleAverage ((s • (fun z : ℂ => extension Ω v (x + z • w))) +
    (fun _ => d)) 0 r
  rw [circleAverage_add hi.const_smul (circleIntegrable_const d 0 r), circleAverage_smul,
    smul_eq_mul, circleAverage_const]
  exact mono (h.2 x w r hr inside)

/-- All unit-interval tests have the same bound after a fixed affine change. -/
theorem CapacityTest.affine (h : CapacityTest (psh Ω) v) (hs : 0 < s) (d : ℝ) :
    psh Ω (fun x => s * v x + d) ∧ ∃ C : ℝ, ∀ x, |s * v x + d| ≤ C := by
  have bd (x : Ω) : |v x| ≤ 1 := (abs_of_nonneg (h.2 x).1).trans_le (h.2 x).2
  refine ⟨h.1.const_mul_add bd hs.le d, s + |d|, fun x => (abs_add_le _ _).trans ?_⟩
  rw [abs_mul, abs_of_pos hs]
  exact add_le_add_left (mul_le_of_le_one_right hs.le (bd x)) _

/-- Translate the negative normalization to the capacity convention. -/
theorem psh.capacityTest_add_one (h : psh Ω v) (bd : ∀ x, v x ∈ Icc (-1 : ℝ) 0) :
    CapacityTest (psh Ω) (fun x => v x + 1) := by
  have bound (x : Ω) : |v x| ≤ 1 := abs_le.mpr ⟨(bd x).1, (bd x).2.trans zero_le_one⟩
  refine ⟨by simpa only [one_mul] using h.const_mul_add bound zero_le_one 1,?_⟩
  intro x
  exact ⟨neg_le_iff_add_nonneg.mp (bd x).1, add_le_of_nonpos_left (bd x).2⟩

end Kahler.InverseCapacity
