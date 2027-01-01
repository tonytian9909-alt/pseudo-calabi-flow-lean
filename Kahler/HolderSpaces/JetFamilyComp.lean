module

public import Kahler.HolderSpaces.JetFamilyAt
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Tactic.NormNum

/-! # A chain rule for parameter-dependent little Hölder jets -/
@[expose] public section
namespace Kahler.Little
open Set Filter Function
open scoped Topology

variable {A W V E : Type*} [TopologicalSpace A]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {β : ℝ} {b : A} {x : W}
open ContinuousLinearMap

/-- The product rule on the composition of two first derivatives.
Both derivatives on the right are evaluated in the original spaces. -/
theorem second_comp {f : V → E} {g : W → V}
    (h : ContDiffAt ℝ 2 f (g x)) (k : ContDiffAt ℝ 2 g x) :
    fderiv ℝ (fderiv ℝ (f ∘ g)) x =
      (compL ℝ W V E (fderiv ℝ f (g x))).comp (fderiv ℝ (fderiv ℝ g) x) +
      ((compL ℝ W V E).flip (fderiv ℝ g x)).comp
        ((fderiv ℝ (fderiv ℝ f) (g x)).comp (fderiv ℝ g x)) := by
  have df := (h.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have dg := (k.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have d := k.differentiableAt (by norm_num)
  have e : fderiv ℝ (f ∘ g) =ᶠ[𝓝 x] fun y => (fderiv ℝ f (g y)).comp (fderiv ℝ g y) := by
    filter_upwards [k.continuousAt.eventually (h.eventually (by simp)),
      k.eventually (by simp)] with y a c
    exact fderiv_comp y (a.differentiableAt (by norm_num)) (c.differentiableAt (by norm_num))
  refine e.fderiv_eq.trans ((fderiv_clm_comp (df.comp x d) dg).trans ?_)
  rw [fderiv_comp x df d]
  rfl

namespace JetFamilyAt

theorem comp {f : A → V → E} {g : A → W → V} (h : JetFamilyAt β f b (g b x))
    (hb : 0 < β) (k : JetFamilyAt β g b x)
    (lip : ∃ K : NNReal, ∀ᶠ p : A × W × W in 𝓝 (b,x,x),
      dist (g p.1 p.2.1) (g p.1 p.2.2) ≤ K * dist p.2.1 p.2.2) :
    JetFamilyAt β (fun a => f a ∘ g a) b x := by
  have near : ∀ᶠ p : A × W in 𝓝 (b,x), ContDiffAt ℝ 2 (f p.1) (g p.1 p.2) :=
    (continuousAt_fst.prodMk_nhds k.value.value).eventually h.regular
  have d := h.first.comp (g := g) hb k.value.value lip
  have d₂ := h.second.comp (g := g) hb k.value.value lip
  refine ⟨(near.and k.regular).mono fun p dp => dp.1.comp p.2 dp.2,
    h.value.comp (g := g) hb k.value.value lip, (d.clm_comp k.first).congr ?_, ?_⟩
  · filter_upwards [near, k.regular] with p hf hg
    exact fderiv_comp p.2 (hf.differentiableAt (by norm_num)) (hg.differentiableAt (by norm_num))
  · have left := (d.map (compL ℝ W V E)).clm_comp k.second
    have right := (k.first.map (compL ℝ W V E).flip).clm_comp (d₂.clm_comp k.first)
    exact (left.add right).congr ((near.and k.regular).mono fun _ p => second_comp p.1 p.2)

theorem comp_smooth {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {p : P}
    {f : P → V → E} {g : P → W → V} (h : JetFamilyAt β f p (g p x))
    (hb : 0 < β) (lt : β < 1) (k : ContDiffAt ℝ 3 (uncurry g) (p,x)) :
    JetFamilyAt β (fun a => f a ∘ g a) p x :=
  h.comp hb (of_contDiffAt hb lt k) (FamilyAt.lip_of_contDiffAt (f := g) (k.of_le (by norm_num)))

end JetFamilyAt
end Kahler.Little
