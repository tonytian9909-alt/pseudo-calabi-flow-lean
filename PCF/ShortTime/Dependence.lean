module

public import Kahler.Parabolic.ParabolicInverse
public import PCF.ShortTime.Cauchy

/-! # Smooth dependence on the initial datum (Chen–Zheng 5.3)

In the reference heat coordinates (g,a), R(g,a) solves u' − D u = g,
u(0) = a. The nonlinear map is (g − (V − D)(R(g,a)), a). Its derivative
is inverted using the linear Cauchy problem, without a density argument.
-/
@[expose] public section
noncomputable section
namespace PCF.ParabolicTheory
open Set Function Filter Kahler.Parabolic Kahler.Parabolic.TimePath
open scoped ContDiff Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace E]
  {ι D : E →L[ℝ] F} {T L C : ℝ}
  {W : ℝ → E →L[ℝ] F}

namespace Operator
open Kahler.Superposition
variable {G : Operator E F} {u : ℝ → E}

/-- Initial data give a smooth map to the path *and* its weak velocity.
The constants and the admissible set are fixed along the reference path. -/
def SmoothFamily (G : Operator E F) (T : ℝ) (u : ℝ → E) : Prop :=
  ∃ (p : E → TimePath T E) (q : E → TimePath T F),
    EqOn (read (p (u 0))) u (Icc 0 T) ∧ ContDiffAt ℝ ∞ p (u 0) ∧ ContDiffAt ℝ ∞ q (u 0) ∧
    ∀ᶠ b in 𝓝 (u 0), read (p b) 0 = b ∧ G.Solution (read (p b)) (Icc 0 T) ∧
      ∀ t, q b t = G.velocity (p b t)

variable [CompleteSpace F]

theorem smooth_family (op : IsOpen G.U) (sm : ContDiffOn ℝ ∞ G.velocity G.U)
    (s : G.Solution u (Icc 0 T)) (ht : 0 < T) (hl : T ≤ L) (h : Heat G.ι D L C)
    (c : WellPosed G.ι W 0 T)
    (dv : ∀ t ∈ Icc 0 T, HasFDerivAt (fun x => G.velocity x - D x)
      (W t - D) (u t)) : G.SmoothFamily T u := by
  let f := fun x => G.velocity x - D x
  have sf : ContDiffOn ℝ ∞ f G.U := sm.sub D.contDiff.contDiffOn
  have df := ((contDiffOn_infty_iff_fderiv_of_isOpen op).mp sf).2.continuousOn
  obtain ⟨R,sol⟩ := h.coordinates ht hl
  let v := pack s.cont
  have vu : ∀ t, v t ∈ G.U := fun t => s.adm t.2
  let z := (subst f v, u 0)
  have e : R z = v := by
    have hu : Solves G.ι D T z.2 (read z.1) u := by
      refine ⟨s.cont, rfl, cont _, fun t ts => ?_⟩
      rw [at_mem _ ts, show z.1 = subst f v from rfl, subst_apply sf.continuousOn vu]
      change HasDerivWithinAt _ (D (u t) + (G.velocity (u t) - D (u t))) _ _
      rw [add_sub_cancel]
      exact s.deriv _ ts
    exact TimePath.ext ((h.unique ht hl (sol z) hu).trans (restrict_eq s.cont))
  let B := applyFamily (subst (fderiv ℝ f) v)
  have ev (w : TimePath T E) (t : Icc (0:ℝ) T) :
      B w t = W t (w t) - D (w t) := by
    unfold B
    rw [applyFamily_apply, subst_apply df vu]
    change fderiv ℝ f (u t) _ = _
    rw [(show HasFDerivAt f _ _ from dv t t.2).fderiv]
    rfl
  let Φ := fun y : TimePath T F × E => (y.1 - subst f (R y), y.2)
  have ds : HasFDerivAt (subst f) B (R z) := by
    rw [e]
    exact derivative op (sf.differentiableOn (by simp)) df v vu
  have dΦ := (hasFDerivAt_fst.sub (ds.comp z R.hasFDerivAt)).prodMk
    (hasFDerivAt_snd (p := z))
  have smooth : ContDiffAt ℝ ∞ Φ z := by
    have a : ContDiffAt ℝ ∞ (subst f) (R z) := by rw [e]; exact smoothAt op sf v vu
    exact (contDiffAt_fst.sub (a.comp z R.contDiff.contDiffAt)).prodMk contDiffAt_snd
  let j := ContinuousLinearMap.inr ℝ (TimePath T F) E
  have base : Φ z = j (u 0) := by
    change (subst f v - subst f (R z), u 0) = (0, u 0)
    rw [e, sub_self]
  obtain ⟨y, ye, sy, ly⟩ := Kahler.SmoothBranch.lift smooth dΦ
    (residual_bijective c h ht hl R sol B ev) base j.contDiff.contDiffAt
  let p := R ∘ y
  have sp : ContDiffAt ℝ ∞ p (u 0) := R.contDiff.contDiffAt.comp _ sy
  have pe : p (u 0) = v := by rw [show p (u 0) = R (y (u 0)) from rfl, ye, e]
  have pu : ∀ t, p (u 0) t ∈ G.U := pe.symm ▸ vu
  refine ⟨p, subst G.velocity ∘ p, ?_, sp, (smoothAt op sm _ pu).comp _ sp, ?_⟩
  · rw [pe]
    exact (restrict_eq s.cont).symm
  filter_upwards [ly, sp.continuousAt.preimage_mem_nhds (within op _ pu)] with b hb hm
  have hu : ∀ t, p b t ∈ G.U := hm
  obtain ⟨h₁,h₂⟩ : (y b).1 - subst f (p b) = 0 ∧ (y b).2 = b := Prod.mk.inj hb
  have a := sol (y b)
  refine ⟨a.initial.trans h₂, ⟨a.cont, ?_, ?_⟩, subst_apply sm.continuousOn hu⟩
  · intro t ts
    rw [at_mem _ ts]
    exact hu _
  · intro t ts
    have da := a.deriv t ts
    rw [sub_eq_zero.mp h₁, at_mem (subst f (p b)) ts, subst_apply sf.continuousOn hu] at da
    change HasDerivWithinAt _ (D (read (p b) t) + (G.velocity (p b ⟨t,ts⟩) - D (p b ⟨t,ts⟩))) _ _ at da
    rw [at_mem _ ts, add_sub_cancel] at da
    rw [at_mem _ ts]
    exact da

end Operator
end PCF.ParabolicTheory
