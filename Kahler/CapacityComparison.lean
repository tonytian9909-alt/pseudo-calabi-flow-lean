module

public import Kahler.Pluripotential.RelativeCapacity

/-! # The sublevel capacity estimate in Claim 5.16

The input is the Bedford–Taylor comparison principle for two bounded
plurisubharmonic functions with asymptotically ordered boundary values.
Compare against a shifted test taking values between -γ and zero.
Keep all masses in the extended nonnegative reals.
-/
@[expose] public section
namespace Kahler.InverseCapacity
open MeasureTheory Set

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- External comparison principle. The boundary condition is expressed
outside compact subsets of the domain itself. -/
def SublevelComparison (PSH : (X → ℝ) → Prop) (MA : (X → ℝ) → Measure X) : Prop :=
  ∀ u v, PSH u → PSH v → (∃ C : ℝ, ∀ x, |u x| ≤ C ∧ |v x| ≤ C) →
    (∀ ε : ℝ, 0 < ε → ∃ K : Set X, IsCompact K ∧ ∀ x, x ∉ K → v x ≤ u x + ε) →
    MA v {x | u x < v x} ≤ MA u {x | u x < v x}

variable {PSH : (X → ℝ) → Prop} {MA : (X → ℝ) → Measure X}
  {N : ℕ} {γ : ℝ} {h w : X → ℝ} {V : Set X}

/-- A negative competitor bounded below by -γ dominates h strictly on V. -/
theorem SublevelComparison.sublevel_mass (cmp : SublevelComparison PSH MA)
    (hh : PSH h) (bh : ∀ x, h x ∈ Icc (-1 : ℝ) 0)
    (boundary : ∀ ε : ℝ, 0 < ε → ∃ K : Set X, IsCompact K ∧ ∀ x, x ∉ K → -ε ≤ h x)
    (hw : PSH w) (bw : ∀ x, w x ∈ Icc (-γ) 0)
    (low : ∀ x ∈ V, h x < -γ) : MA w V ≤ MA h univ := by
  have bound : ∃ C : ℝ, ∀ x, |h x| ≤ C ∧ |w x| ≤ C := by
    refine ⟨max 1 γ, fun x => ?_⟩
    rw [abs_of_nonpos (bh x).2, abs_of_nonpos (bw x).2]
    exact ⟨(neg_le.mp (bh x).1).trans (le_max_left _ _),
      (neg_le.mp (bw x).1).trans (le_max_right _ _)⟩
  have order (ε : ℝ) (he : 0 < ε) :
      ∃ K : Set X, IsCompact K ∧ ∀ x, x ∉ K → w x ≤ h x + ε := by
    obtain ⟨K,ck,out⟩ := boundary ε he
    exact ⟨K,ck,fun x hx => (bw x).2.trans (neg_le_iff_add_nonneg.mp (out x hx))⟩
  have sub : V ⊆ {x | h x < w x} := fun x hx => (low x hx).trans_le (bw x).1
  exact (measure_mono sub).trans ((cmp h w hh hw bound order).trans (measure_mono (subset_univ _)))

/-- For each test v use w = γ v − γ. Cancel only the positive finite
scaling factor, so the estimate also applies to infinite total mass. -/
theorem SublevelComparison.relativeCapacity_le (cmp : SublevelComparison PSH MA)
    (scale : AffineScaling PSH MA N)
    (affine : ∀ v, CapacityTest PSH v → ∀ s d : ℝ, 0 < s → PSH (fun x => s * v x + d))
    (hh : PSH h) (bh : ∀ x, h x ∈ Icc (-1 : ℝ) 0)
    (boundary : ∀ ε : ℝ, 0 < ε → ∃ K : Set X, IsCompact K ∧ ∀ x, x ∉ K → -ε ≤ h x)
    (pos : 0 < γ) (low : ∀ x ∈ V, h x < -γ) :
    relativeCapacity PSH MA V ≤ ENNReal.ofReal ((γ^N)⁻¹) * MA h univ := by
  refine relativeCapacity_le_iff.mpr fun v hv => ?_
  have bw (x : X) : γ * v x + -γ ∈ Icc (-γ) 0 := by
    refine ⟨le_add_of_nonneg_left (mul_nonneg pos.le (hv.2 x).1),?_⟩
    rw [← sub_eq_add_neg]
    exact sub_nonpos.mpr (mul_le_of_le_one_right pos.le (hv.2 x).2)
  have mass := cmp.sublevel_mass hh bh boundary (affine v hv γ (-γ) pos) bw low
  rw [scale v hv γ (-γ) pos, smul_apply, smul_eq_mul] at mass
  have hp := pow_pos pos N
  refine le_trans ?_ (mul_le_mul_right mass (ENNReal.ofReal ((γ^N)⁻¹)))
  rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.mpr hp).le,
    inv_mul_cancel₀ hp.ne', ENNReal.ofReal_one, one_mul]

end Kahler.InverseCapacity
