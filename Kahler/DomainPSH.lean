module

public import Kahler.Polydisc
public import Kahler.Pluripotential.PlurisubharmonicMax
import Kahler.CoverSegment

/-! # Plurisubharmonic exhaustions and weights

The domain and weight predicates use comparison with harmonic functions
on complex discs. The existing C² criterion `continuousPSHOn_iff_gram`
identifies both with the corresponding coordinate inequalities.
-/

@[expose] public section
namespace Kahler
open ComplexCoordinates ComplexHessian
open PotentialChart (complexify smooth_complexify)
open scoped ContDiff ComplexOrder

/-- An open connected domain exhausted by a smooth plurisubharmonic function. -/
structure PSHDomain {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (U : Set E) : Prop where
  isOpen : IsOpen U
  isConnected : IsConnected U
  exhaustion : ∃ ρ : E → ℝ, ContDiffOn ℝ ∞ ρ U ∧ ContinuousPSHOn U ρ ∧
    ∀ c : ℝ, IsCompact {x | x ∈ U ∧ ρ x ≤ c}

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Set (ι → ℂ)}

theorem WeaklyPseudoconvex.psh_exhaustion (h : WeaklyPseudoconvex U) :
    ∃ ρ : (ι → ℂ) → ℝ, ContDiffOn ℝ ∞ ρ U ∧ ContinuousPSHOn U ρ ∧
      ∀ c : ℝ, IsCompact {x | x ∈ U ∧ ρ x ≤ c} := by
  obtain ⟨ρ, reg, pos, compact⟩ := h.exhaustion
  exact ⟨ρ, reg, (continuousPSHOn_iff_gram h.isOpen (reg.of_le (by simp))).mpr pos, compact⟩

theorem WeaklyPseudoconvex.pshDomain (h : WeaklyPseudoconvex U) : PSHDomain U :=
  ⟨h.isOpen, h.isConnected, h.psh_exhaustion⟩

theorem PSHDomain.weaklyPseudoconvex (h : PSHDomain U) : WeaklyPseudoconvex U := by
  obtain ⟨ρ, reg, psh, compact⟩ := h.exhaustion
  exact ⟨h.isOpen, h.isConnected, ρ, reg,
    (continuousPSHOn_iff_gram h.isOpen (reg.of_le (by simp))).mp psh, compact⟩

/-- The lower curvature bound for a weight relative to a reference potential.
The equivalence itself needs neither positivity of the reference nor a sign on δ. -/
theorem continuousPSHOn_sub_mul_iff_gram {Ψ P : (ι → ℂ) → ℝ} (op : IsOpen U)
    (regΨ : ContDiffOn ℝ 2 Ψ U) (regP : ContDiffOn ℝ 2 P U) (δ : ℝ) :
    ContinuousPSHOn U (fun x => Ψ x - δ * P x) ↔
      ∀ y ∈ U, (gram X Y (complexify Ψ) y - δ • gram X Y (complexify P) y).PosSemidef := by
  rw [continuousPSHOn_iff_gram op (regΨ.sub (contDiffOn_const.mul regP))]
  refine forall_congr' fun y => forall_congr' fun hy => ?_
  have eq := gram_real_linear X Y 1 (-δ) ((smooth_complexify regΨ).contDiffAt (op.mem_nhds hy))
    ((smooth_complexify regP).contDiffAt (op.mem_nhds hy))
  simp only [one_mul, neg_mul, one_smul, neg_smul, ← sub_eq_add_neg] at eq
  rw [eq]

end Kahler
