module

public import PCF.Dissipation.VelocityEnergy
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # A minimizing initial potential is stationary

Mabuchi's first variation is used only at interior times. The one-sided
equation at the initial time recovers stationarity there, without any
continuity hypothesis on dissipation at that endpoint.
-/
@[expose] public section
namespace PCF.Flow.ParabolicTheory
open Set Filter

variable {H X : Type*} {m : Model H X} {φ : ℝ → H} {T : ℝ}

/-- Each evaluation is constant on a finite forward interval if the
speed vanishes at all its interior times. -/
theorem potential_eq_of_zero_speed (sol : m.Solution φ (Ico 0 T))
    (zero : ∀ t ∈ Ioo 0 T, ∀ x, speed m (φ t) x = 0) (x : X) :
    ∀ t ∈ Ico 0 T, m.potential (φ t) x = m.potential (φ 0) x := by
  intro t ht
  rcases ht.1.eq_or_lt with eq | pos
  · rw [eq]
  have cont : ContinuousOn (fun r => m.potential (φ r) x) (Ico 0 T) :=
    fun s hs => (sol.2 s hs x).continuousWithinAt
  have deriv (s : ℝ) (hs : s ∈ Ioo 0 t) :
      HasDerivAt (fun r => m.potential (φ r) x) 0 s := by
    have mem : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    exact ((sol.2 s (Ioo_subset_Ico_self mem) x).congr_deriv (zero s mem x)).hasDerivAt
      (Ico_mem_nhds mem.1 mem.2)
  obtain ⟨_,_,e⟩ := exists_hasDerivAt_eq_slope _ (fun _ => 0) pos
    (cont.mono (Icc_subset_Ico_right ht.2)) deriv
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp e.symm).resolve_right (sub_ne_zero.mpr pos.ne'))

theorem diss_zero_of_minimum {D : H → ℝ} (law : External.EnergyDissipation m D)
    (nn : ∀ h, 0 ≤ D h) (stationary : ∀ h, D h = 0 ↔ ∀ x, speed m h x = 0)
    (ht : 0 < T) (sol : m.Solution φ (Ico 0 T))
    (min : ∀ h, m.mabuchi (φ 0) ≤ m.mabuchi h) : D (φ 0) = 0 := by
  have start : (0:ℝ) ∈ Ico 0 T := left_mem_Ico.mpr ht
  have drop := drop_of_dissipation law nn φ (some T) sol
  have zero (t : ℝ) (hi : t ∈ Ioo 0 T) : ∀ x, speed m (φ t) x = 0 := by
    have optimum : IsLocalMin (m.mabuchi ∘ φ) t :=
      Eventually.of_forall fun s => (drop start (Ioo_subset_Ico_self hi) hi.1.le).trans (min (φ s))
    obtain ⟨r,tr,rt⟩ := exists_between hi.2
    have de := (law φ _ sol 0 r (Icc_subset_Ico_right rt)).2 t ⟨hi.1,tr⟩
    exact (stationary _).mp (neg_eq_zero.mp (optimum.hasDerivAt_eq_zero de))
  apply (stationary _).mpr
  intro x
  refine (uniqueDiffOn_Ico _ _ 0 start).eq_deriv _ (sol.2 0 start x) ?_
  exact (hasDerivWithinAt_const _ _ (m.potential (φ 0) x)).congr_of_mem
    (potential_eq_of_zero_speed sol zero x) start

end PCF.Flow.ParabolicTheory
