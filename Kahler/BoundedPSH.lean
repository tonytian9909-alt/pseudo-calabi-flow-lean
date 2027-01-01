module

public import Kahler.CapacityAffine
public import Kahler.Hyperconvex

/-! # Bounded competitors for local envelopes

All competitors are finite and bounded individually. The bound may
depend on the competitor. This ensures genuine circle integrability
without a global integrability assumption on the domain.
-/
@[expose] public section
namespace Kahler.InverseCapacity
open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

def boundedPSH (Ω : Set E) (v : Ω → ℝ) : Prop :=
  psh Ω v ∧ ∃ C : ℝ, ∀ x, |v x| ≤ C

theorem boundedPSH_const (Ω : Set E) (c : ℝ) : boundedPSH Ω (fun _ => c) :=
  ⟨psh_const Ω c,|c|,fun _ => le_rfl⟩

variable {Ω : Set E} {h : Ω → ℝ} {b : ℝ}

theorem boundedPSH.smul (p : boundedPSH Ω h) (hb : 0 ≤ b) : boundedPSH Ω (b • h) := by
  obtain ⟨ps,C,bd⟩ := p
  refine ⟨?_,b*C,fun x => ?_⟩
  · simpa only [Pi.smul_def,smul_eq_mul,add_zero] using ps.const_mul_add bd hb 0
  · rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg hb]
    exact mul_le_mul_of_nonneg_left (bd x) hb

end Kahler.InverseCapacity
