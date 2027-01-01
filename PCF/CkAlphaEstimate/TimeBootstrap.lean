module

public import PCF.ShortTime.Nonlinear
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Kahler.ConvexParameter

/-! # Time regularity of a strong path from spatial regularity of the velocity

The equation starts in the weak space. At order m, smoothness of the
velocity map justifies differentiating the equation m times there.
A continuous lift of that derivative gives the next strong derivative,
including both endpoints of the interval. No bounded inverse of the
inclusion is required.
-/

@[expose] public section
namespace PCF.ParabolicTheory.Operator.Solution
open Set Function
open scoped ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Operator E F} {u : ℝ → E}

/-- Differentiate the equation in the weak space at every order for which
the strong path is already regular. -/
theorem weak_time_derivative {s : Set ℝ} (sol : G.Solution u s) (hs : UniqueDiffOn ℝ s)
    (smooth : ContDiffOn ℝ ∞ G.velocity G.U) {m : ℕ} (hu : ContDiffOn ℝ m u s)
    {t : ℝ} (ht : t ∈ s) :
    HasDerivWithinAt (fun r => G.ι (iteratedDerivWithin m u s r))
      (iteratedDerivWithin m (G.velocity ∘ u) s t) s t := by
  have eq : EqOn (derivWithin (G.ι ∘ u) s) (G.velocity ∘ u) s :=
    fun r hr => (sol.deriv r hr).derivWithin (hs r hr)
  have reg : ContDiffOn ℝ (m+1 : ℕ) (G.ι ∘ u) s := by
    rw [Nat.cast_succ,contDiffOn_succ_iff_derivWithin hs]
    exact ⟨fun r hr => (sol.deriv r hr).differentiableWithinAt,by simp,
      (((smooth.of_le (by simp)).comp hu sol.adm).congr eq)⟩
  have d := (reg.differentiableOn_iteratedDerivWithin (m := m)
    (Nat.cast_lt.mpr (Nat.lt_succ_self m)) hs t ht).hasDerivWithinAt
  rw [← iteratedDerivWithin_succ, iteratedDerivWithin_succ', iteratedDerivWithin_congr eq ht] at d
  refine d.congr_of_mem (fun r hr => ?_) ht
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin (f := G.ι ∘ u),
    G.ι.iteratedFDerivWithin_comp_left (hu r hr) hs hr le_rfl]
  rfl

variable [CompleteSpace E] [CompleteSpace F]

private theorem lift_derivative {ι : E →L[ℝ] F} (inj : Injective ι)
    {s : Set ℝ} (cv : Convex ℝ s) {v : ℝ → E} (ct : ContinuousOn v s)
    (weak : ∀ t ∈ s, HasDerivWithinAt (fun r => ι (u r)) (ι (v t)) s t)
    {t : ℝ} (ht : t ∈ s) : HasDerivWithinAt u (v t) s t := by
  have c : ContinuousOn (fun r => ContinuousLinearMap.toSpanSingleton ℝ (v r)) s :=
    (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := E)).continuous.comp_continuousOn ct
  rw [hasDerivWithinAt_iff_hasFDerivWithinAt]
  refine Kahler.hasFDerivWithinAt_of_eval (fun _ : Unit => ι)
    (fun _ _ h => inj (h ())) cv c ?_ ht
  intro r hr _
  rw [ContinuousLinearMap.comp_toSpanSingleton]
  exact (weak r hr).hasFDerivWithinAt

/-- Transfer spatial regularity from each velocity derivative to the
next time derivative of the path. Only the given solution enters the step. -/
theorem time_bootstrap {T : ℝ} {R : (ℝ → E) → Prop} {S : (ℝ → F) → Prop}
    (sol : G.Solution u (Icc 0 T)) (ht : 0 < T) (inj : Injective G.ι)
    (smooth : ContDiffOn ℝ ∞ G.velocity G.U) (hu : R u)
    (congr : ∀ {v w}, R v → EqOn v w (Icc 0 T) → R w)
    (lift : ∀ w, S w → ∃ v, R v ∧ ContinuousOn v (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, G.ι (v t) = w t)
    (step : ∀ m : ℕ, ContDiffOn ℝ m u (Icc 0 T) →
      (∀ j ≤ m, R (iteratedDerivWithin j u (Icc 0 T))) →
      S (iteratedDerivWithin m (G.velocity ∘ u) (Icc 0 T))) :
    (∀ m, R (iteratedDerivWithin m u (Icc 0 T))) ∧ ContDiffOn ℝ ∞ u (Icc 0 T) := by
  let s := Icc (0:ℝ) T
  have hs : UniqueDiffOn ℝ s := uniqueDiffOn_Icc ht
  have levels (m : ℕ) : ContDiffOn ℝ m u s ∧ ∀ j ≤ m, R (iteratedDerivWithin j u s) := by
    induction m with
    | zero => simpa only [Nat.cast_zero,contDiffOn_zero,Nat.le_zero,forall_eq,
        iteratedDerivWithin_zero] using And.intro sol.cont hu
    | succ m ih =>
      obtain ⟨v,hv,ct,e⟩ := lift _ (step m ih.1 ih.2)
      have d (t : ℝ) (h : t ∈ s) : HasDerivWithinAt (iteratedDerivWithin m u s) (v t) s t := by
        refine lift_derivative inj (convex_Icc _ _) ct ?_ h
        intro r hr
        rw [e r hr]
        exact sol.weak_time_derivative hs smooth ih.1 hr
      have eq : EqOn (derivWithin (iteratedDerivWithin m u s) s) v s :=
        fun t h => (d t h).derivWithin (hs t h)
      refine ⟨(contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin hs).mpr
        ⟨ih.1,(contDiffOn_one_iff_derivWithin hs).mpr
          ⟨fun t h => (d t h).differentiableWithinAt,ct.congr eq⟩⟩,?_⟩
      intro j hj
      rcases Nat.eq_or_lt_of_le hj with rfl | h
      · rw [iteratedDerivWithin_succ]
        exact congr hv eq.symm
      · exact ih.2 j (Nat.le_of_lt_succ h)
  exact ⟨fun m => (levels m).2 m le_rfl,contDiffOn_infty.mpr fun m => (levels m).1⟩

end PCF.ParabolicTheory.Operator.Solution
