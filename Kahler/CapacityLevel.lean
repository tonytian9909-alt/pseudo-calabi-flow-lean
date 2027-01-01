module

public import Kahler.Pluripotential.RelativeCapacity
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # Relative capacity of a positive level

Tian–Zheng (5.28), after (5.30). Only the pairing with the fiber
energy needs to converge. The approximate tests need not be defined
on the whole domain, and the limiting measure may have infinite mass
near the boundary.
-/
@[expose] public section
namespace Kahler.InverseCapacity
open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {X : Type*} [MeasurableSpace X] {PSH : (X → ℝ) → Prop}
  {MA : (X → ℝ) → Measure X} {b : X → ℝ} {τ C : ℝ}

/-- A common weight dominates a positive constant on the set.
Finiteness of the level is proved for each test before passing to ℝ. -/
theorem relativeCapacity_le_of_weight {F : Set X} (ht : 0 < τ)
    (hn : ∀ x, 0 ≤ b x) (level : ∀ x ∈ F, τ ≤ b x)
    (bound : ∀ v, CapacityTest PSH v →
      Integrable b (MA v) ∧ (∫ x, b x ∂MA v) ≤ C) :
    relativeCapacity PSH MA F ≤ ENNReal.ofReal (C / τ) := by
  refine relativeCapacity_le_iff.mpr fun v hv => ?_
  obtain ⟨hi,le⟩ := bound v hv
  have h := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hn) hi τ
  refine (measure_mono (μ := MA v) (show F ⊆ {x | τ ≤ b x} from fun x => level x)).trans ?_
  rw [← ENNReal.ofReal_toReal (hi.measure_ge_lt_top ht).ne]
  exact ENNReal.ofReal_le_ofReal ((le_div_iff₀' ht).mpr (h.trans le))

variable [TopologicalSpace X] [OpensMeasurableSpace X]
  {ι : Type*} {l : Filter ι} [l.NeBot]

/-- The choice of approximants and even their first valid index may
depend on the test. The bound C must be uniform over all tests. -/
theorem relativeCapacity_level_of_tendsto (ht : 0 < τ) (hb : Continuous b)
    (hc : HasCompactSupport b) (hn : ∀ x, 0 ≤ b x)
    (loc : ∀ v, CapacityTest PSH v → IsLocallyFiniteMeasure (MA v))
    (approx : ∀ v, CapacityTest PSH v → ∃ a : ι → ℝ,
      Tendsto a l (𝓝 (∫ x, b x ∂MA v)) ∧ ∀ᶠ i in l, a i ≤ C) :
    relativeCapacity PSH MA {x | τ/2 ≤ b x} ≤ ENNReal.ofReal (2*C/τ) := by
  rw [show 2*C/τ = C/(τ/2) by rw [div_div_eq_mul_div, mul_comm C]]
  refine relativeCapacity_le_of_weight (half_pos ht) hn (fun _ h => h) fun v hv => ?_
  let := loc v hv
  obtain ⟨a,lim,bound⟩ := approx v hv
  exact ⟨hb.integrable_of_hasCompactSupport hc, le_of_tendsto lim bound⟩

/-- A measure formulation for weak convergence on compactly supported
tests. No convergence of masses on the closed superlevel is required. -/
theorem relativeCapacity_level_of_measures (ht : 0 < τ) (hb : Continuous b)
    (hc : HasCompactSupport b) (hn : ∀ x, 0 ≤ b x)
    (loc : ∀ v, CapacityTest PSH v → IsLocallyFiniteMeasure (MA v))
    (approx : ∀ v, CapacityTest PSH v → ∃ μ : ι → Measure X,
      Tendsto (fun i => ∫ x, b x ∂μ i) l (𝓝 (∫ x, b x ∂MA v)) ∧
        ∀ᶠ i in l, (∫ x, b x ∂μ i) ≤ C) :
    relativeCapacity PSH MA {x | τ/2 ≤ b x} ≤ ENNReal.ofReal (2*C/τ) := by
  refine relativeCapacity_level_of_tendsto (l := l) ht hb hc hn loc fun v hv => ?_
  obtain ⟨μ,lim,bound⟩ := approx v hv
  exact ⟨_,lim,bound⟩

/-- On the domain itself the same weight still has compact support.
Only the ambient support inclusion is required. -/
theorem relativeCapacity_level_on {E : Set X} {psh : (E → ℝ) → Prop}
    {localMA : (E → ℝ) → Measure E} (ht : 0 < τ) (hb : Continuous b)
    (hc : HasCompactSupport b) (inc : tsupport b ⊆ E) (hn : ∀ x, 0 ≤ b x)
    (loc : ∀ v, CapacityTest psh v → IsLocallyFiniteMeasure (localMA v))
    (approx : ∀ v, CapacityTest psh v → ∃ a : ι → ℝ,
      Tendsto a l (𝓝 (∫ x : E, b x ∂localMA v)) ∧ ∀ᶠ i in l, a i ≤ C) :
    relativeCapacity psh localMA (Subtype.val ⁻¹' {x | τ/2 ≤ b x}) ≤
      ENNReal.ofReal (2*C/τ) := by
  have cp : IsCompact ((Subtype.val : E → X) ⁻¹' tsupport b) :=
    Topology.IsInducing.subtypeVal.isCompact_preimage' hc (by rwa [Subtype.range_coe])
  have compact : HasCompactSupport (b ∘ (Subtype.val : E → X)) :=
    cp.of_isClosed_subset (isClosed_tsupport _) (tsupport_comp_subset_preimage b continuous_subtypeVal)
  exact relativeCapacity_level_of_tendsto ht (hb.comp continuous_subtypeVal) compact
    (fun x => hn x) loc approx

end Kahler.InverseCapacity
