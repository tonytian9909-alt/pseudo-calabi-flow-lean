module

public import PCF.Convergence.LocalGeometry
import Mathlib.Tactic.Linarith

/-! # Dissipation and displacement up to a finite time

No control after the endpoint of the interval is used. In particular,
the first use of the spectral gap does not assume that the solution
stays in the spectral neighbourhood for all future time.
-/
@[expose] public section
namespace PCF.Flow.ParabolicTheory.CompactGeometry
open Set PCF.ParabolicTheory.Stability

variable {H X V Z : Type*} [TopologicalSpace H]
  {m : Model H X} {q : Observables H X} {K : Set H} {ψ : ℝ → H} {c τ T : ℝ}
  (a : CompactGeometry V Z m q K)
  (gap : ∀ v, a.rayleigh.admissible v → c * a.rayleigh.grad v ≤ a.rayleigh.pure v)
  (sol : m.Solution ψ (Ici 0))

include a in
theorem nonneg (h : H) (hk : h ∈ K) : 0 ≤ q.diss h := by
  rw [← show a.rayleigh.grad (⟨h,hk⟩,a.test ⟨h,hk⟩) = q.diss h from a.energy _]
  exact (a.spectrum.nonneg _).1

include gap sol in
theorem derivative (t : ℝ) (ht : 0 < t) (hk : ψ t ∈ K) (small : a.defect (ψ t) ≤ c) :
    ∃ d, HasDerivAt (q.diss ∘ ψ) d t ∧ d ≤ -c * q.diss (ψ t) := by
  obtain ⟨d,hd,w,bound⟩ := a.variation ψ sol t ht hk
  have g := gap _ (a.admissible ⟨_,hk⟩)
  rw [a.energy] at g
  exact ⟨d,hd,w.absorb g (a.nonneg _ hk) small bound⟩

include gap sol in
theorem dissipation_on (ht : 0 < τ) (hT : τ ≤ T)
    (inside : ∀ t ∈ Icc τ T, ψ t ∈ K ∧ a.defect (ψ t) ≤ c) :
    q.diss (ψ T) ≤ q.diss (ψ τ) * Real.exp (-c*(T-τ)) := by
  have deriv (t : ℝ) (h : t ∈ Icc τ T) :=
    a.derivative gap sol t (ht.trans_le h.1) (inside t h).1 (inside t h).2
  have cont : ContinuousOn (q.diss ∘ ψ) (Icc τ T) := by
    intro t h
    obtain ⟨_,d,_⟩ := deriv t h
    exact d.continuousAt.continuousWithinAt
  rw [mul_comm]
  exact Estimates.exp_bound_of_deriv (q.diss ∘ ψ) hT cont (fun _ h => deriv _ (Ioo_subset_Icc_self h))

include gap sol in
/-- Split the displacement budget equally between the value at the
first positive time and the distance still to travel. -/
theorem stay_on (ht : 0 < τ) (hT : τ ≤ T) (hc : 0 < c)
    (inside : ∀ t ∈ Icc τ T, ψ t ∈ K ∧ a.defect (ψ t) ≤ c)
    {A : ℝ} (ha : 0 < A) (interp : ∀ h ∈ K, ∀ x, |speed m h x|^4 ≤ A * q.diss h)
    {d : ℝ} (hd : 0 < d) (init : q.diss (ψ τ) ≤ (d/2 * (c/4))^4 / A)
    {l : H} (small : ∀ x, |m.potential (ψ τ) x - m.potential l x| ≤ d/2) :
    ∀ x, |m.potential (ψ T) x - m.potential l x| ≤ d := by
  let B := d/2 * (c/4)
  have hb : 0 < B := by unfold B; positivity
  intro x
  have cont : ContinuousOn (fun t => m.potential (ψ t) x) (Icc τ T) :=
    fun t h => (sol.2 t (ht.le.trans h.1) x).continuousWithinAt.mono
      (fun _ hh => ht.le.trans hh.1)
  have bound (t) (h : t ∈ Ioo τ T) : |speed m (ψ t) x| ≤ B * Real.exp (-(c/4)*(t-τ)) := by
    have decay := a.dissipation_on gap sol ht h.1.le (fun _ hu => inside _
      ⟨hu.1,hu.2.trans h.2.le⟩)
    exact fourth_decay hb ha init ((interp _ (inside t (Ioo_subset_Icc_self h)).1 x).trans
      (mul_le_mul_of_nonneg_left decay ha.le))
  have disp := displacement_on (show 0 < c/4 by positivity) hb.le hT cont
    (v := fun t => speed m (ψ t) x) (fun t h => (sol.2 t (ht.trans h.1).le x).hasDerivAt
      (Ici_mem_nhds (ht.trans h.1))) bound
  rw [sub_self,mul_zero,Real.exp_zero,mul_one,
    show B / (c/4) = d/2 from mul_div_cancel_right₀ _ (by positivity)] at disp
  exact (abs_sub_le _ _ _).trans ((add_le_add disp (small x)).trans_eq (add_halves d))

end PCF.Flow.ParabolicTheory.CompactGeometry
