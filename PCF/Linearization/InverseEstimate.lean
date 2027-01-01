module

public import Kahler.Parabolic.ParabolicPerturbation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The inverse estimate on a prescribed time interval

Chen–Zheng (5.14): prescribed finite time and the inverse estimate.

In (5.23) the perturbation of the principal operator is A = Δφ − D.
Q is the negative pressure variation of (5.6), in the domain space.
The time weight replaces the continuation argument after (5.33).
-/
@[expose] public section
noncomputable section
namespace PCF.ParabolicTheory
open Set Kahler.Parabolic Kahler.WeightedPath

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ι D : E →L[ℝ] F} {T L C η M B : ℝ} {a : E} {f : ℝ → F} {u v : ℝ → E}
  {A : ℝ → E →L[ℝ] F} {Q : ℝ → E →L[ℝ] E}

structure Coefficients (A : ℝ → E →L[ℝ] F) (Q : ℝ → E →L[ℝ] E)
    (T C η M : ℝ) : Prop where
  continuousA : ContinuousOn A (Icc 0 T)
  continuousQ : ContinuousOn Q (Icc 0 T)
  principal : 0 ≤ η
  lower : 0 ≤ M
  normA : ∀ t ∈ Icc 0 T, ‖A t‖ ≤ η
  normQ : ∀ t ∈ Icc 0 T, ‖Q t‖ ≤ M
  small : C * η ≤ 1/4

def linearSource (ι : E →L[ℝ] F) (A : ℝ → E →L[ℝ] F) (Q : ℝ → E →L[ℝ] E)
    (f : ℝ → F) (u : ℝ → E) := source ι (fun t => A t) (fun t => Q t) f u

abbrev LinearSolution (ι D : E →L[ℝ] F) (A : ℝ → E →L[ℝ] F) (Q : ℝ → E →L[ℝ] E)
    (T : ℝ) (a : E) (f : ℝ → F) (u : ℝ → E) :=
  Solves ι D T a (linearSource ι A Q f u) u

namespace Coefficients
variable (c : Coefficients A Q T C η M)
include c

theorem perturbation :
    Perturbation univ T C η M (fun t => A t) (fun t => Q t) := by
  have m : MapsTo Prod.fst (Icc 0 T ×ˢ (univ : Set E)) (Icc 0 T) := fun _ ht => ht.1
  refine ⟨c.principal, c.lower, c.small, ?_, ?_, ?_, ?_⟩
  · exact (c.continuousA.comp continuousOn_fst m).clm_apply continuousOn_snd
  · exact (c.continuousQ.comp continuousOn_fst m).clm_apply continuousOn_snd
  · intro t ht x _ y _
    rw [← map_sub]
    exact ((A t).le_opNorm _).trans (mul_le_mul_of_nonneg_right (c.normA _ ht) (norm_nonneg _))
  · intro t ht x _ y _
    rw [← map_sub]
    exact ((Q t).le_opNorm _).trans (mul_le_mul_of_nonneg_right (c.normQ _ ht) (norm_nonneg _))

variable (h : Heat ι D L C) (ht : 0 < T) (hl : T ≤ L)
include h ht hl

/-- The pressure operator is not required to be small. Only the principal
perturbation has a smallness condition. -/
theorem solve [CompleteSpace E] (a : E) (hf : ContinuousOn f (Icc 0 T)) :
    ∃ u, LinearSolution ι D A Q T a f u := by
  obtain ⟨z, hz⟩ := h.solve T ht hl a f hf
  obtain ⟨r,hr⟩ := isCompact_Icc.exists_bound_of_continuousOn hz.cont
  have pos : 0 ≤ r := (norm_nonneg _).trans (hr _ (left_mem_Icc.mpr ht.le))
  have e : linearSource ι A Q f 0 = f := by ext; simp [linearSource, source]
  have init : Solves ι D T a (linearSource ι A Q f 0) z := e.symm ▸ hz
  obtain ⟨u, _, sol⟩ := c.perturbation.solve h ht hl hf
    (show 0 ≤ 2*r by positivity) (fun _ _ _ _ => mem_univ _) init (by
      intro t ts
      rw [mul_div_cancel_left₀ r (by norm_num : (2:ℝ) ≠ 0)]
      exact (hr t ts).trans (le_mul_of_one_le_left pos
        (one_le_weight (rate_pos h.pos c.lower).le ts.1)))
  exact ⟨u,sol⟩

theorem unique (hu : LinearSolution ι D A Q T a f u)
    (hv : LinearSolution ι D A Q T a f v) : EqOn u v (Icc 0 T) :=
  c.perturbation.unique h ht hl (mapsTo_univ _ _) (mapsTo_univ _ _) hu hv

theorem spatial (hu : LinearSolution ι D A Q T a f u) (hb : 0 ≤ B)
    (hf : ∀ t ∈ Icc 0 T, ‖f t‖ ≤ B) (t) (ts : t ∈ Icc 0 T) :
    ‖u t‖ ≤ weight (rate C M) L * (2*(C*(‖a‖+B))) := by
  have zero : LinearSolution ι D A Q T 0 0 0 := by
    have e : linearSource ι A Q (0 : ℝ → F) 0 = 0 := by ext; simp [linearSource, source]
    unfold LinearSolution
    rw [e]
    exact Solves.zero
  have d := c.perturbation.dependence h ht hl (mapsTo_univ _ _) (mapsTo_univ _ _)
    hu zero hb (by simpa using hf) t ts
  simp only [Pi.zero_apply, sub_zero] at d
  have := h.pos
  exact d.trans (mul_le_mul_of_nonneg_right
    (weight_mono (rate_pos h.pos c.lower).le (ts.2.trans hl)) (by positivity))

/-- Domain and velocity estimate (5.33). The coefficient depends on the
upper horizon L and on the reference and perturbation bounds, before
choosing the initial state, forcing, subinterval or solution. -/
theorem estimate (hu : LinearSolution ι D A Q T a f u) (hb : 0 ≤ B)
    (hf : ∀ t ∈ Icc 0 T, ‖f t‖ ≤ B) (t) (ts : t ∈ Icc 0 T) :
    ∃ y : F, HasDerivWithinAt (fun r => ι (u r)) y (Icc 0 T) t ∧
      ‖u t‖ + ‖y‖ ≤ (1 + (1 + ‖D‖ + η + ‖ι‖*M) * weight (rate C M) L * (2*C)) * (‖a‖+B) := by
  refine ⟨_, hu.deriv t ts, ?_⟩
  have ha := ((A t).le_opNorm (u t)).trans
    (mul_le_mul_of_nonneg_right (c.normA t ts) (norm_nonneg _))
  have hq := ((Q t).le_opNorm (u t)).trans
    (mul_le_mul_of_nonneg_right (c.normQ t ts) (norm_nonneg _))
  have hi := (ι.le_opNorm _).trans (mul_le_mul_of_nonneg_left hq (norm_nonneg ι))
  have h₁ := (norm_add_le _ _).trans (add_le_add (hf t ts) ha)
  have h₂ := (norm_add_le _ _).trans (add_le_add h₁ hi)
  have h₃ := (norm_add_le _ _).trans (add_le_add (D.le_opNorm (u t)) h₂)
  have he := c.principal
  have hm := c.lower
  apply (add_le_add (le_refl ‖u t‖) h₃).trans
  have h₄ := mul_le_mul_of_nonneg_left (c.spatial h ht hl hu hb hf t ts)
    (show 0 ≤ (1 + ‖D‖ + η + ‖ι‖*M) by positivity)
  linarith only [h₄, norm_nonneg a]

end Coefficients
end PCF.ParabolicTheory
