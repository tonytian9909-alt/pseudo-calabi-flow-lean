module

public import Kahler.Parabolic.ParabolicResponse
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith

/-! # Graph coordinates for a parabolic problem

Use the forcing and initial value as independent Banach coordinates.
Completeness of the space of strong solutions need not be assumed.
-/
@[expose] public section
noncomputable section
namespace Kahler.Parabolic
open Set

abbrev TimePath (T : ℝ) (E : Type*) [TopologicalSpace E] := C(↥(Icc (0:ℝ) T), E)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ι D : E →L[ℝ] F} {T L C : ℝ} {a : E} {f : ℝ → F} {u v : ℝ → E}

namespace TimePath
omit [NormedSpace ℝ E]

def pack (h : ContinuousOn u (Icc (0:ℝ) T)) : TimePath T E :=
  ⟨_,continuousOn_iff_continuous_domRestrict.mp h⟩

def read (p : TimePath T E) (t : ℝ) := if h : t ∈ Icc 0 T then p ⟨t,h⟩ else 0

theorem at_mem (p : TimePath T E) {t : ℝ} (ht : t ∈ Icc 0 T) :
    read p t = p ⟨t,ht⟩ := dite_eq_left ht

theorem cont (p : TimePath T E) : ContinuousOn (read p) (Icc 0 T) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact p.continuous.congr (fun t => (at_mem p t.2).symm)

theorem restrict_eq (h : ContinuousOn u (Icc (0:ℝ) T)) :
    EqOn u (read (pack h)) (Icc 0 T) := fun _ ht => (at_mem (pack h) ht).symm

theorem ext {p q : TimePath T E} (eq : EqOn (read p) (read q) (Icc 0 T)) : p = q := by
  ext t
  simpa only [at_mem _ t.2] using eq t.2

end TimePath

namespace Heat
open TimePath

variable (h : Heat ι D L C) (ht : 0 < T) (hl : T ≤ L)
include h ht hl

theorem unique (hu : Solves ι D T a f u) (hv : Solves ι D T a f v) :
    EqOn u v (Icc 0 T) := by
  intro t ts
  have e := h.schauder T ht hl _ _ _ (hu.sub hv) t ts 0 (by simp)
  simpa [sub_eq_zero] using e

/-- Read the solution as a continuous linear function of its coordinates. -/
theorem coordinates :
    ∃ R : (TimePath T F × E) →L[ℝ] TimePath T E,
      ∀ z, Solves ι D T z.2 (read z.1) (read (R z)) := by
  choose u sol using fun z : TimePath T F × E => h.solve T ht hl z.2 _ (cont z.1)
  let r : (TimePath T F × E) → TimePath T E := fun z => pack (sol z).cont
  have eq (z) : Solves ι D T z.2 (read z.1) (read (r z)) :=
    (sol z).congr ht.le (restrict_eq _) (fun _ _ => rfl)
  let lin : (TimePath T F × E) →ₗ[ℝ] TimePath T E := {
    toFun := r
    map_add' := by
      intro x y
      apply sub_eq_iff_eq_add.mp
      apply TimePath.ext
      apply h.unique ht hl _ (eq x)
      have s := (eq (x+y)).sub (eq y)
      simp only [Prod.snd_add, add_sub_cancel_right] at s
      exact s.congr ht.le (by intro t ts; simp [at_mem _ ts]) (by intro t ts; simp [at_mem _ ts])
    map_smul' := by
      intro c x
      apply TimePath.ext
      apply h.unique ht hl (eq (c • x))
      have s : Solves ι D T (c • x.2) (c • read x.1) (c • read (r x)) := by
        refine ⟨(eq x).cont.const_smul _, congrArg (c • ·) (eq x).initial,
          (eq x).data.const_smul _, ?_⟩
        intro t ts
        simpa only [Pi.smul_apply, map_smul, smul_add] using!
          ((eq x).deriv t ts).const_smul c
      exact s.congr ht.le (by intro t ts; simp [at_mem _ ts]) (by intro t ts; simp [at_mem _ ts]) }
  refine ⟨lin.mkContinuous (2*C) ?_, eq⟩
  intro z
  apply (ContinuousMap.norm_le _ (mul_nonneg (mul_nonneg (by norm_num) h.pos.le) (norm_nonneg z))).mpr
  intro t
  have b := h.schauder T ht hl _ _ _ (eq z) t t.2 ‖z.1‖ (by
    intro s ss
    rw [at_mem _ (Icc_subset_Icc_right t.2.2 ss)]
    exact ContinuousMap.norm_coe_le_norm _ _)
  rw [at_mem _ t.2] at b
  apply b.trans
  rw [Prod.norm_def]
  have d := mul_le_mul_of_nonneg_left
    (add_le_add (le_max_right ‖z.1‖ ‖z.2‖) (le_max_left ‖z.1‖ ‖z.2‖)) h.pos.le
  linarith only [d]

end Heat
end Kahler.Parabolic
