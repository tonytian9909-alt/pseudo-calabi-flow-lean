module

public import Kahler.Superposition
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! # Smooth parameter dependence of time derivatives

Work on a compact time set with unique derivatives, including its
endpoints. Iterating the first order chain rule on pairs (z, z') avoids
an expansion over set partitions. At every order the parameter acts on
a uniform path space.
-/
@[expose] public section
namespace Kahler
open Set Filter Superposition
open scoped ContDiff Topology

variable {E F W : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {s : Set ℝ} [CompactSpace s]

/-- A local representative in the uniform path norm. The family itself
need not be continuous away from the parameter of interest. -/
def SmoothPathAt (z : W → ℝ → E) (s : Set ℝ) [CompactSpace s] (a : W) : Prop :=
  ∃ v : W → C(↥s,E), ContDiffAt ℝ ∞ v a ∧ ∀ᶠ b in 𝓝 a, ∀ t : s, v b t = z b t

namespace SmoothPathAt
variable {a : W} {z : W → ℝ → E} {w : W → ℝ → F}

theorem congr {y : W → ℝ → E} (h : SmoothPathAt z s a)
    (eq : ∀ᶠ b in 𝓝 a, EqOn (z b) (y b) s) : SmoothPathAt y s a := by
  obtain ⟨v,hv,e⟩ := h
  refine ⟨v,hv,?_⟩
  filter_upwards [eq,e] with b eb hb t
  exact (hb t).trans (eb t.2)

theorem prodMk (h : SmoothPathAt z s a) (g : SmoothPathAt w s a) :
    SmoothPathAt (fun b t => (z b t,w b t)) s a := by
  obtain ⟨v,hv,e⟩ := h
  obtain ⟨u,hu,d⟩ := g
  let L := (ContinuousLinearMap.inl ℝ E F).compLeftContinuous ℝ ↥s
  let R := (ContinuousLinearMap.inr ℝ E F).compLeftContinuous ℝ ↥s
  refine ⟨_,(L.contDiff.contDiffAt.comp a hv).add (R.contDiff.contDiffAt.comp a hu),?_⟩
  filter_upwards [e,d] with b eb db t
  change (v b t, (0 : F)) + ((0 : E),u b t) = _
  simp only [Prod.mk_add_mk,add_zero,zero_add,eb,db]

theorem comp {V : E → F} {D : Set E} (h : SmoothPathAt z s a) (op : IsOpen D)
    (reg : ContDiffOn ℝ ∞ V D) (inside : MapsTo (z a) s D) :
    SmoothPathAt (fun b => V ∘ z b) s a := by
  obtain ⟨v,hv,e⟩ := h
  obtain ⟨S,hS,eq⟩ := smooth op reg (v a) (fun t => by rw [e.self_of_nhds]; exact inside t.2)
  refine ⟨_,hS.comp a hv,?_⟩
  filter_upwards [hv.continuousAt.eventually eq,e] with b eb hb t
  exact (eb t).trans (congrArg V (hb t))

theorem parameter_deriv (j : ℕ) :
    SmoothPathAt (fun b => iteratedDerivWithin j (fun _ => b) s) s a := by
  let L : W →L[ℝ] C(↥s,W) := ContinuousLinearMap.const ℝ _
  by_cases hj : j = 0
  · exact ⟨L,L.contDiff.contDiffAt,Eventually.of_forall fun b t => by
      change b = iteratedDerivWithin j (fun _ => b) s t
      rw [iteratedDerivWithin_const, ite_eq_left hj]⟩
  · exact ⟨fun _ => 0,contDiffAt_const,Eventually.of_forall fun b t => by
      change (0 : W) = iteratedDerivWithin j (fun _ => b) s t
      rw [iteratedDerivWithin_const, ite_eq_right hj]⟩

theorem prod_deriv (hs : UniqueDiffOn ℝ s) {k : ℕ}
    (hz : ∀ b, ContDiffOn ℝ k (z b) s) (hw : ∀ b, ContDiffOn ℝ k (w b) s)
    (h : SmoothPathAt (fun b => iteratedDerivWithin k (z b) s) s a)
    (g : SmoothPathAt (fun b => iteratedDerivWithin k (w b) s) s a) :
    SmoothPathAt (fun b => iteratedDerivWithin k (fun t => (z b t,w b t)) s) s a := by
  refine (h.prodMk g).congr (Eventually.of_forall fun b t ht => ?_)
  have r := (hz b).prodMk (hw b)
  apply Prod.ext
  · have e := (ContinuousLinearMap.fst ℝ E F).iteratedFDerivWithin_comp_left (r t ht) hs ht le_rfl
    exact DFunLike.congr_fun e (fun _ => 1)
  · have e := (ContinuousLinearMap.snd ℝ E F).iteratedFDerivWithin_comp_left (r t ht) hs ht le_rfl
    exact DFunLike.congr_fun e (fun _ => 1)

theorem comp_deriv (hs : UniqueDiffOn ℝ s) {k : ℕ} {V : E → F} {D : Set E}
    (op : IsOpen D) (reg : ContDiffOn ℝ ∞ V D)
    (inside : ∀ᶠ b in 𝓝 a, MapsTo (z b) s D)
    (hz : ∀ b, ContDiffOn ℝ k (z b) s)
    (smooth : ∀ j ≤ k, SmoothPathAt (fun b => iteratedDerivWithin j (z b) s) s a) :
    SmoothPathAt (fun b => iteratedDerivWithin k (V ∘ z b) s) s a := by
  induction k generalizing E with
  | zero =>
    simp only [iteratedDerivWithin_zero]
    have h := smooth 0 le_rfl
    simp only [iteratedDerivWithin_zero] at h
    exact h.comp op reg inside.self_of_nhds
  | succ k ih =>
    let y := fun b t => (z b t,derivWithin (z b) s t)
    let dV := fun p : E × E => fderiv ℝ V p.1 p.2
    have dr : ContDiffOn ℝ ∞ dV (D ×ˢ univ) :=
      ((reg.fderiv_of_isOpen (m := ∞) op (by simp)).comp
        (contDiffOn_fst (s := D ×ˢ (univ : Set E))) (fun _ h => h.1)).clm_apply contDiffOn_snd
    have base (b) : ContDiffOn ℝ k (z b) s := (hz b).of_le (by simp)
    have der (b) : ContDiffOn ℝ k (derivWithin (z b) s) s :=
      (hz b).derivWithin hs (by simp)
    have mixed (j : ℕ) (hj : j ≤ k) :
        SmoothPathAt (fun b => iteratedDerivWithin j (y b) s) s a := by
      have r := smooth (j+1) (Nat.succ_le_succ hj)
      simp only [iteratedDerivWithin_succ'] at r
      exact prod_deriv hs (fun b => (base b).of_le (by exact_mod_cast hj))
        (fun b => (der b).of_le (by exact_mod_cast hj)) (smooth _ (Nat.le_succ_of_le hj)) r
    have next := ih (z := y) (op.prod isOpen_univ) dr
      (inside.mono fun _ hb _ ht => ⟨hb ht,mem_univ _⟩)
      (fun b => (base b).prodMk (der b)) mixed
    refine next.congr ?_
    filter_upwards [inside] with b hb
    rw [iteratedDerivWithin_succ']
    apply iteratedDerivWithin_congr
    intro t ht
    have d := ((reg.contDiffAt (op.mem_nhds (hb ht))).differentiableAt (by simp)).hasFDerivAt
    exact ((d.comp_hasDerivWithinAt t
      (((hz b).differentiableOn (by simp) t ht).hasDerivWithinAt)).derivWithin (hs t ht)).symm

end SmoothPathAt
end Kahler
