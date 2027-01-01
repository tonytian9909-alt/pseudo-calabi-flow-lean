module

public import Kahler.Pluripotential.LocalContinuousWedgeProduct
public import Kahler.CapacityLevel
public import Kahler.Pluripotential.PSHDecreasing

/-! # From smooth weighted bounds to relative capacity

The compact neighborhood and smooth weight are fixed before taking the
supremum. The sequence can depend on the bounded plurisubharmonic test.
-/
@[expose] public section
noncomputable section
namespace Kahler.InverseCapacity
open Set MeasureTheory Filter LocalMixed
open scoped Topology ContDiff ComplexOrder

variable {m : ℕ} {Ω K : Set (Fin m → ℂ)} {v : Ω → ℝ}
  {MA : (Ω → ℝ) → Measure Ω} {b : (Fin m → ℂ) → ℝ} {τ C : ℝ}
local notation "B" => (Fin m → ℂ)

/-- The sequence is independent of the weight. Its members are
normalized smooth PSH tests, though only their shifts are monotone. -/
theorem CapacityTest.smooth_pairings (hv : CapacityTest (psh Ω) v) (op : IsOpen Ω)
    (ck : IsCompact K) (sub : K ⊆ Ω) :
    ∃ g : ℕ → B → ℝ, (∀ j, ContDiff ℝ ∞ (g j) ∧ ContinuousPSHOn (interior K) (g j) ∧
      ∀ x ∈ interior K, g j x ∈ Icc (0:ℝ) 1) ∧
      ∀ μ : Measure Ω, IsLocalMA v μ → ∀ b : B → ℝ, ContDiff ℝ ∞ b → tsupport b ⊆ interior K →
        Tendsto (fun j => ∫ y, b y * topWedgeDensity (form (g j) y)) atTop
          (𝓝 (∫ x : Ω, b x ∂μ)) := by
  obtain ⟨g,d,ok,lim⟩ := hv.decreasing volume op ck sub
  exact ⟨g,fun j => ⟨(ok j).1,(ok j).2.1,fun x hx => (ok j).2.2 x (interior_subset hx)⟩,
    fun _ meas _ reg supp => meas.shifted ck sub g d (fun j => (ok j).1)
      (fun j => (ok j).2.1) lim reg supp⟩

/-- The bound is only needed on a neighborhood of the specified compact
set. No convergence of masses of superlevel sets is used. -/
theorem relativeCapacity_of_smooth (op : IsOpen Ω)
    (ma : ∀ v, CapacityTest (psh Ω) v → IsLocalMA v (MA v))
    (ht : 0 < τ) (ck : IsCompact K) (sub : K ⊆ Ω)
    (reg : ContDiff ℝ ∞ b) (supp : tsupport b ⊆ K) (nn : ∀ y, 0 ≤ b y)
    (est : ∀ U : Set B, IsOpen U → K ⊆ U → U ⊆ Ω →
      ∀ g : B → ℝ, ContDiff ℝ ∞ g → ContinuousPSHOn U g →
      (∀ x ∈ U, g x ∈ Icc (0:ℝ) 1) →
        (∫ y, b y * topWedgeDensity (form g y)) ≤ C) :
    relativeCapacity (psh Ω) MA (Subtype.val ⁻¹' {x | τ/2 ≤ b x}) ≤
      ENNReal.ofReal (2*C/τ) := by
  obtain ⟨L,cl,near,lo⟩ := exists_compact_between ck op sub
  have comp : HasCompactSupport b := ck.of_isClosed_subset (isClosed_tsupport _) supp
  refine relativeCapacity_level_on (l := atTop (α := ℕ)) ht reg.continuous comp
    (supp.trans sub) nn (fun v hv => (ma v hv).locallyFinite) ?_
  intro v hv
  obtain ⟨g,ok,lim⟩ := hv.smooth_pairings op cl lo
  exact ⟨_,lim _ (ma v hv) b reg (supp.trans near), Eventually.of_forall fun j =>
    est _ isOpen_interior near (interior_subset.trans lo) (g j) (ok j).1
      (ok j).2.1 (ok j).2.2⟩

end Kahler.InverseCapacity
