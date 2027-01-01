module

public import Kahler.Pluripotential.CirclePSH
public import Kahler.Pluripotential.RelativeCapacity
public import Mathlib.Topology.Semicontinuity.Defs

/-! # Bounded plurisubharmonic tests on a subdomain

Extending by the upper bound makes a test globally upper semicontinuous.
The circle inequalities are required only on discs contained in the domain,
where they are independent of the values chosen outside it.
-/
@[expose] public section
noncomputable section
namespace Kahler
open Set Metric Filter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The submean property only uses values at the centre and on the circle. -/
theorem CircleSubmeanOn.congr {Ω : Set E} {u w : E → ℝ}
    (h : CircleSubmeanOn Ω u) (eq : EqOn u w Ω) : CircleSubmeanOn Ω w := by
  intro x v r hr inside
  have hx : x ∈ Ω := by simpa using inside 0 (mem_closedBall_self hr.le)
  have edge : EqOn (fun z : ℂ => u (x + z • v)) (fun z : ℂ => w (x + z • v))
      (sphere 0 |r|) := by
    rw [abs_of_pos hr]
    exact fun z hz => eq (inside z (sphere_subset_closedBall hz))
  rw [← eq hx, ← Real.circleAverage_congr_sphere edge]
  exact h x v r hr inside

namespace InverseCapacity

section Extension
variable {X : Type*} {Ω : Set X} {v : Ω → ℝ}

/-- Give a local test its upper bound everywhere outside the domain. -/
def extension (Ω : Set X) (v : Ω → ℝ) (x : X) : ℝ := by
  classical
  exact if hx : x ∈ Ω then v ⟨x,hx⟩ else 1

theorem extension_of_mem {x : X} (hx : x ∈ Ω) : extension Ω v x = v ⟨x,hx⟩ := by
  simp [extension, hx]

@[simp] theorem extension_coe (x : Ω) : extension Ω v x = v x :=
  extension_of_mem x.property

theorem extension_of_notMem {x : X} (hx : x ∉ Ω) : extension Ω v x = 1 := by
  simp [extension, hx]

@[simp] theorem domRestrict_extension : Ω.domRestrict (extension Ω v) = v :=
  funext fun x => extension_coe x

theorem CapacityTest.extension_mem {P : (Ω → ℝ) → Prop} (hv : CapacityTest P v) (x : X) :
    extension Ω v x ∈ Icc (0 : ℝ) 1 := by
  by_cases hx : x ∈ Ω
  · rw [extension_of_mem hx]
    exact hv.2 _
  · rw [extension_of_notMem hx]
    exact right_mem_Icc.mpr zero_le_one

/-- Openness is used at interior points. At every exterior point, including
the boundary, the extension already attains its global upper bound. -/
theorem upperSemicontinuous_extension [TopologicalSpace X] (op : IsOpen Ω)
    (usc : UpperSemicontinuous v) (bd : ∀ x, v x ≤ 1) :
    UpperSemicontinuous (extension Ω v) := by
  have localU : UpperSemicontinuousOn (extension Ω v) Ω :=
    upperSemicontinuous_restrict_iff.mp (by rw [domRestrict_extension]; exact usc)
  intro x a ha
  by_cases hx : x ∈ Ω
  · have h := localU x hx a ha
    rwa [nhdsWithin_eq_nhds.mpr (op.mem_nhds hx)] at h
  · rw [extension_of_notMem hx] at ha
    refine Eventually.of_forall fun y => ?_
    change extension Ω v y < a
    by_cases hy : y ∈ Ω
    · rw [extension_of_mem hy]
      exact (bd _).trans_lt ha
    · rwa [extension_of_notMem hy]

end Extension

/-- Finite plurisubharmonic functions on the subtype, tested on affine discs. -/
def psh (Ω : Set E) (v : Ω → ℝ) : Prop :=
  UpperSemicontinuous v ∧ CircleSubmeanOn Ω (extension Ω v)

variable {Ω : Set E} {v : Ω → ℝ}

/-- A test originally defined in the ambient space can be checked before restriction. -/
theorem psh_domRestrict_iff {u : E → ℝ} :
    psh Ω (Ω.domRestrict u) ↔ UpperSemicontinuousOn u Ω ∧ CircleSubmeanOn Ω u := by
  have eq : EqOn (extension Ω (Ω.domRestrict u)) u Ω := fun _ hx => extension_of_mem hx
  rw [psh, upperSemicontinuous_restrict_iff]
  exact and_congr_right fun _ => ⟨fun h => h.congr eq, fun h => h.congr eq.symm⟩

/-- The global bounds and regularity needed for averaging, together with
the local submean property. -/
theorem CapacityTest.extension_properties (hv : CapacityTest (psh Ω) v) (op : IsOpen Ω) :
    UpperSemicontinuous (extension Ω v) ∧
      (∀ x, extension Ω v x ∈ Icc (0 : ℝ) 1) ∧ CircleSubmeanOn Ω (extension Ω v) :=
  ⟨upperSemicontinuous_extension op hv.1.1 (fun x => (hv.2 x).2), hv.extension_mem, hv.1.2⟩

end InverseCapacity
end Kahler
