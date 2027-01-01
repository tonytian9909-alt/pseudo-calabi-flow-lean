module

public import Kahler.WeightedFixedPoint
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A principal parabolic operator with two forcing spaces

E is the spatial domain, F the lower order space. We separate the Schauder
bound for F forcing and the integrated semigroup bound for E forcing.
-/
@[expose] public section
noncomputable section
namespace Kahler.Parabolic
open Set WeightedPath

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ι D : E →L[ℝ] F} {T L C : ℝ} {a b : E} {f g : ℝ → F} {u v : ℝ → E}

/-- The time derivative takes values in the weak norm up to the endpoints. -/
structure Solves (ι D : E →L[ℝ] F) (T : ℝ) (a : E) (f : ℝ → F) (u : ℝ → E) : Prop where
  cont : ContinuousOn u (Icc 0 T)
  initial : u 0 = a
  data : ContinuousOn f (Icc 0 T)
  deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun r => ι (u r)) (D (u t) + f t) (Icc 0 T) t

namespace Solves

theorem restrict (h : Solves ι D L a f u) (ht : T ≤ L) : Solves ι D T a f u :=
  ⟨h.cont.mono (Icc_subset_Icc_right ht), h.initial, h.data.mono (Icc_subset_Icc_right ht), fun t ts =>
    (h.deriv t (Icc_subset_Icc_right ht ts)).mono (Icc_subset_Icc_right ht)⟩

theorem congr (h : Solves ι D T a f u) (ht : 0 ≤ T) (e : EqOn u v (Icc 0 T))
    (e' : EqOn f g (Icc 0 T)) : Solves ι D T a g v := by
  refine ⟨h.cont.congr e.symm, (e (left_mem_Icc.mpr ht)).symm.trans h.initial, h.data.congr e'.symm, ?_⟩
  intro t ts
  rw [← e ts, ← e' ts]
  exact (h.deriv t ts).congr (fun s hs => congrArg ι (e hs).symm) (congrArg ι (e ts).symm)

theorem sub (h : Solves ι D T a f u) (k : Solves ι D T b g v) :
    Solves ι D T (a-b) (f-g) (u-v) := by
  refine ⟨h.cont.sub k.cont, congrArg₂ (· - ·) h.initial k.initial, h.data.sub k.data, ?_⟩
  intro t ht
  simpa only [Pi.sub_apply, map_sub, add_sub_add_comm] using! (h.deriv t ht).sub (k.deriv t ht)

theorem zero : Solves ι D T 0 0 0 := by
  refine ⟨continuousOn_const, rfl, continuousOn_const, ?_⟩
  intro t _
  simpa using hasDerivWithinAt_const t (Icc 0 T) (0 : F)

end Solves

/-- Only the reference heat equation. The upper endpoint L is fixed.
Shorter intervals use the very same constants. -/
structure Heat (ι D : E →L[ℝ] F) (L C : ℝ) : Prop where
  pos : 0 < C
  solve : ∀ T, 0 < T → T ≤ L → ∀ a f, ContinuousOn f (Icc 0 T) →
    ∃ u, Solves ι D T a f u
  schauder : ∀ T, 0 < T → T ≤ L → ∀ a f u, Solves ι D T a f u →
    ∀ t ∈ Icc 0 T, ∀ B : ℝ, (∀ s ∈ Icc 0 t, ‖f s‖ ≤ B) → ‖u t‖ ≤ C * (‖a‖ + B)
  duhamel : ∀ T, 0 < T → T ≤ L → ∀ q : ℝ → E, ContinuousOn q (Icc 0 T) →
    ∀ u, Solves ι D T 0 (ι ∘ q) u → ∀ t ∈ Icc 0 T,
      ‖u t‖ ≤ C * ∫ s in (0:ℝ)..t, ‖q s‖

theorem Heat.split (h : Heat ι D L C) (ht : 0 < T) (hl : T ≤ L)
    (sol : Solves ι D T a f u) {q : ℝ → E} (hq : ContinuousOn q (Icc 0 T))
    {t B : ℝ} (hs : t ∈ Icc 0 T) (hb : ∀ s ∈ Icc 0 t, ‖f s - ι (q s)‖ ≤ B) :
    ‖u t‖ ≤ C * (‖a‖ + B) + C * ∫ s in (0:ℝ)..t, ‖q s‖ := by
  obtain ⟨z, hz⟩ := h.solve T ht hl 0 _ (ι.continuous.comp_continuousOn hq)
  have d := sol.sub hz
  rw [sub_zero] at d
  exact (norm_le_norm_sub_add (u t) (z t)).trans (add_le_add
    (h.schauder T ht hl a _ _ d t hs B hb) (h.duhamel T ht hl q hq z hz t hs))

def weight (k t : ℝ) : ℝ := Real.exp (k*t)

theorem weight_pos (k t : ℝ) : 0 < weight k t := Real.exp_pos _

theorem weight_cont (k : ℝ) : Continuous (weight k) :=
  Real.continuous_exp.comp (continuous_const.mul continuous_id)

theorem weight_mono {k : ℝ} (hk : 0 ≤ k) : Monotone (weight k) :=
  fun _ _ h => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hk)

theorem one_le_weight {k t : ℝ} (hk : 0 ≤ k) (ht : 0 ≤ t) : 1 ≤ weight k t :=
  Real.one_le_exp (mul_nonneg hk ht)

theorem integral_weight {k t : ℝ} (hk : 0 < k) :
    (∫ s in (0:ℝ)..t, weight k s) ≤ k⁻¹ * weight k t := by
  unfold weight
  rw [intervalIntegral.integral_comp_mul_left Real.exp hk.ne', integral_exp, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (Real.exp_pos _).le) (by positivity)

/-- Increasing the pressure bound changes the weight but does not shrink
the allowed principal perturbation. -/
def rate (C M : ℝ) := 1 + 4*C*M

theorem rate_pos {M : ℝ} (hc : 0 < C) (hm : 0 ≤ M) : 0 < rate C M := by
  unfold rate
  positivity

theorem budget {M η : ℝ} (hc : 0 < C) (hm : 0 ≤ M) (he : C * η ≤ 1/4) :
    C * η + C*M*(rate C M)⁻¹ ≤ 1/2 := by
  have h : C*M*(rate C M)⁻¹ ≤ 1/4 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (rate_pos hc hm)]
    unfold rate
    linarith
  linarith

end Kahler.Parabolic
