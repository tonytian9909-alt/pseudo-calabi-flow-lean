module

public import Kahler.CapacityNull
public import Kahler.CapacityComparison
public import Kahler.Hyperconvex
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! # Contact and relative capacity in (5.31)

The translated test bounds the mass from above. For the reverse
inequality discard the capacity-zero exception and compare at every
strict sublevel below the contact depth. The limit works even if the
total mass is infinite.
-/
@[expose] public section
namespace Kahler.InverseCapacity
open Set MeasureTheory Filter
open scoped Topology ENNReal

section
variable {X : Type*} [MeasurableSpace X] {N : ℕ} {PSH : (X → ℝ) → Prop}
  {MA : (X → ℝ) → Measure X} {h : X → ℝ} {F Z : Set X}

/-- Removing a capacity-zero set does not change any test mass. -/
theorem relativeCapacity_sdiff_null (zero : relativeCapacity PSH MA Z = 0) :
    relativeCapacity PSH MA (F \ Z) = relativeCapacity PSH MA F := by
  refine le_antisymm (relativeCapacity_mono sdiff_subset) (relativeCapacity_le_iff.mpr ?_)
  intro v hv
  have null : MA v Z = 0 := bot_unique ((hv.mass_le MA Z).trans_eq zero)
  rw [← measure_sdiff_null (s := F) null]
  exact hv.mass_le MA _

/-- The test h + 1 is enough if the measure is carried by F. -/
theorem AffineScaling.total_le_capacity (scale : AffineScaling PSH MA N)
    (test : CapacityTest PSH (fun x => h x + 1)) (supp : MA h Fᶜ = 0) :
    MA h univ ≤ relativeCapacity PSH MA F := by
  rw [← measure_of_measure_compl_eq_zero supp]
  simpa only [one_pow, ENNReal.ofReal_one, one_mul] using
    scale.mass_le (P := h) (d := -1) test zero_lt_one (fun x => by simp) F

/-- The contact inequality needs no support hypothesis. Take γ up to
one from below so that the comparison set uses a strict inequality. -/
theorem SublevelComparison.capacity_le_total [TopologicalSpace X] (cmp : SublevelComparison PSH MA)
    (scale : AffineScaling PSH MA N)
    (affine : ∀ v, CapacityTest PSH v → ∀ s d : ℝ, 0 < s → PSH (fun x => s * v x + d))
    (p : PSH h) (bd : ∀ x, h x ∈ Icc (-1 : ℝ) 0) (boundary : ZeroLowerBoundary h)
    (zero : relativeCapacity PSH MA {x | x ∈ F ∧ -1 < h x} = 0) :
    relativeCapacity PSH MA F ≤ MA h univ := by
  have lim : Tendsto (fun γ : ℝ => ENNReal.ofReal ((γ^N)⁻¹)) (𝓝[<] 1) (𝓝 1) := by
    have t : Tendsto (fun γ : ℝ => γ) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
    simpa only [one_pow, inv_one, ENNReal.ofReal_one] using
      ENNReal.tendsto_ofReal ((t.pow N).inv₀ (by simp))
  have mul := ENNReal.Tendsto.mul_const (b := MA h univ) lim (.inl one_ne_zero)
  rw [one_mul] at mul
  rw [← relativeCapacity_sdiff_null (F := F) zero]
  refine ge_of_tendsto mul ?_
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with γ lt pos
  refine cmp.relativeCapacity_le scale affine p bd boundary pos ?_
  intro x hx
  have contact : h x ≤ -1 := le_of_not_gt fun gt => hx.2 ⟨hx.1,gt⟩
  exact contact.trans_lt (neg_lt_neg lt)

end

variable {m : ℕ} {Ω : Set (Fin m → ℂ)} {MA : (Ω → ℝ) → Measure Ω}
  {h : Ω → ℝ} {F : Set Ω}

theorem LocalOperator.total_le_capacity (ma : LocalOperator Ω MA) (op : IsOpen Ω)
    (p : psh Ω h) (bd : ∀ x, h x ∈ Icc (-1 : ℝ) 0) (supp : MA h Fᶜ = 0) :
    MA h univ ≤ relativeCapacity (psh Ω) MA F :=
  (ma.affineScaling op).total_le_capacity (p.capacityTest_add_one bd) supp

/-- The relative extremal mass identity, without regularity of F. -/
theorem LocalOperator.contact_capacity (ma : LocalOperator Ω MA) (op : IsOpen Ω)
    (cmp : SublevelComparison (psh Ω) MA) (p : psh Ω h) (bd : ∀ x, h x ∈ Icc (-1 : ℝ) 0)
    (boundary : ZeroLowerBoundary h) (supp : MA h Fᶜ = 0)
    (zero : relativeCapacity (psh Ω) MA {x | x ∈ F ∧ -1 < h x} = 0) :
    MA h univ = MA h F ∧ MA h F = relativeCapacity (psh Ω) MA F := by
  have full := measure_of_measure_compl_eq_zero supp
  refine ⟨full.symm,full.trans (le_antisymm (ma.total_le_capacity op p bd supp) ?_)⟩
  exact cmp.capacity_le_total (ma.affineScaling op) (fun _ hv _ d hs => (hv.affine hs d).1)
    p bd boundary zero

end Kahler.InverseCapacity
