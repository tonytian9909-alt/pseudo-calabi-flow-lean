module

public import PCF.Continuation.Estimates
public import PCF.ShortTime.MaximalSolution
import Mathlib.Tactic.Linarith

/-! # The extension criterion for normalized solutions

Apply the independent Cheng–Tian criterion to the normalized flow. -/

@[expose] public section
namespace PCF.Flow
open Set Filter
open scoped Topology

variable {H X : Type*} {m : Model H X}

/-- The criterion can be studied without constructing a pressure estimate. -/
def Model.criterionEquation (m : Model H X) : ContinuationEstimates.Equation H X where
  n := m.n
  F := m.F
  P := m.P
  solution := m.Solution

/-- The PDE-specific hypotheses at finite time. The analytic estimates
are stated for E = 0. No premise asserts extension at a singular time. -/
structure CriterionInputs [PseudoMetricSpace X] (m : Model H X) where
  norms : ContinuationEstimates.Norms H m.n
  gradientEstimates : ContinuationEstimates.GradientEstimates m.criterionEquation norms
  cited : ContinuationEstimates.External.Continuation m.criterionEquation norms
  start : ContinuationEstimates.UniformStart m.criterionEquation norms
  smooth_local : ∀ φ I, (∀ t ∈ I, ∃ ψ J, m.smooth ψ J ∧ J ∈ 𝓝[I] t ∧ EqOn φ ψ J) →
    m.smooth φ I
  smooth_translate : ∀ φ s T c, m.smooth φ (Ico s T) →
    m.smooth (fun t => φ (t+c)) (Ico (s-c) (T-c))

namespace CriterionInputs
variable [PseudoMetricSpace X] (r : CriterionInputs m)
include r

theorem analysis : ContinuationEstimates.Analysis m.criterionEquation r.norms :=
  ⟨r.gradientEstimates, r.cited.chenHe⟩

theorem cauchy : ContinuationEstimates.Cauchy m.criterionEquation where
  overlap := r.cited.uniqueness
  locality := Model.Solution.locality r.smooth_local
  translate := by
    intro φ s T c sol
    change m.Solution φ (Ico s T) at sol
    refine ⟨r.smooth_translate φ s T c sol.1, ?_⟩
    intro t ht x
    have sub : MapsTo (fun z => z+c) (Ico (s-c) (T-c)) (Ico s T) :=
      fun _ h => ⟨sub_le_iff_le_add.mp h.1, lt_sub_iff_add_lt.mp h.2⟩
    have der := (sol.2 _ (sub ht) x).comp t
      ((hasDerivAt_id' t).add_const c).hasDerivWithinAt sub
    rw [mul_one] at der
    exact der

/-- One uniform start theorem also supplies the ordinary short-time theorem. -/
theorem localInputs [CompactSpace X] (hc : ∀ h, Continuous (m.F h)) : LocalInputs m where
  overlap := r.cited.uniqueness
  smooth_local := r.smooth_local
  short := by
    intro h
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn (hc h).continuousOn
    obtain ⟨τ, hp, start⟩ := r.start B (r.norms.potential r.norms.α h)
    refine ⟨τ, hp, start h ?_ le_rfl⟩
    intro x
    exact (Real.norm_eq_abs _).symm.le.trans (hB x (mem_univ x))

/-- The pressure modulus from (6.3) meets the particular tolerance
obtained in the proof of the continuation criterion. -/
theorem extend (φ : ℝ → H) (T : ℝ) (ht : 0 < T)
    (sol : m.Solution φ (Ico 0 T)) (hb : m.FBound (φ '' Ico 0 T))
    (hm : CommonModulus m.P (φ '' Ico 0 T)) : ExtendsPast m φ T := by
  obtain ⟨B, hp, hF⟩ := hb
  obtain ⟨δ, hδ, cont⟩ := ContinuationEstimates.criterion r.analysis r.cauchy r.start B hp
  obtain ⟨w, hw, near⟩ := hm
  exact cont w hw φ T ht sol (fun t h => hF _ ⟨t, h, rfl⟩)
    (fun t h => near δ hδ _ ⟨t, h, rfl⟩)

end CriterionInputs
end PCF.Flow
