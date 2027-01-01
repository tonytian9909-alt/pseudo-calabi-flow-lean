module

public import Kahler.ProductGeometry.ProductBeltrami
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Removing a zeroth-order term by an extra real variable

The spatial operator is the complex Laplacian, so the real Laplacian
for the product metric l²g + ds² has spatial factor 2/l².
-/
@[expose] public section
namespace Kahler.ComplexCover
open Set

variable {ι κ X : Type*} [Fintype ι] [TopologicalSpace X] {a : ComplexCover ι κ X}
  {W : X → ℝ} {l α : ℝ}

/-- Joint chart regularity, including differentiation in the extra variable. -/
def TwiceProductOn (a : ComplexCover ι κ X) (S : Set (X × ℝ)) (V : X × ℝ → ℝ) : Prop :=
  ∀ (i : κ) (y : ι → ℂ) (s : ℝ), y ∈ (a.e i).source → (a.e i y,s) ∈ S →
    ContDiffAt ℝ 2 (fun p : (ι → ℂ) × ℝ => V (a.e i p.1,p.2)) (y,s)

theorem Twice.exp_lift (reg : a.Twice W) (α : ℝ) (S : Set (X × ℝ)) :
    a.TwiceProductOn S (fun p => Real.exp (α * p.2) * W p.1) := by
  intro i y s hy _
  have d := (reg i).contDiffAt ((a.e i).open_source.mem_nhds hy)
  have spatial : ContDiffAt ℝ 2 ((W ∘ a.e i) ∘ Prod.fst) (y,s) :=
    d.comp (y,s) contDiffAt_fst
  exact (contDiffAt_const.mul contDiffAt_snd).exp.mul spatial

private theorem exp_second (α w s : ℝ) :
    deriv (deriv (fun t => Real.exp (α*t) * w)) s = Real.exp (α*s) * (α^2 * w) := by
  have d (t : ℝ) : HasDerivAt (fun u => Real.exp (α*u)) (Real.exp (α*t) * α) t := by
    simpa using ((hasDerivAt_id' t).const_mul α).exp
  rw [show deriv (fun t => Real.exp (α*t) * w) =
      fun t => Real.exp (α*t) * α * w from funext fun t => ((d t).mul_const w).deriv,
    (((d s).mul_const α).mul_const w).deriv]
  ring

namespace Potential
variable [DecidableEq ι] (k : a.Potential)

theorem productLaplacian_exp (reg : a.Twice W) (hl : 0 < l) (α : ℝ) (p : X × ℝ) :
    k.productLaplacian l (fun z => Real.exp (α*z.2) * W z.1) p =
      Real.exp (α*p.2) * (2/l^2 * k.laplacian W p.1 + α^2 * W p.1) := by
  have lin := k.laplacian_linear reg reg (Real.exp (α*p.2)) 0 p.1
  simp only [zero_mul,add_zero] at lin
  have regV := reg.exp_lift α univ (a.index p.1) (a.point p.1) p.2 (a.point_mem p.1) (mem_univ _)
  rw [k.productLaplacian_eq hl regV, lin, exp_second α (W p.1) p.2]
  ring

/-- The scale l is arbitrary. The growth exponent α is fixed before l. -/
theorem subharmonic_exp_lift (reg : a.Twice W) (hl : 0 < l) (p : X × ℝ)
    (bound : -(α^2 * l^2 / 2) * W p.1 ≤ k.laplacian W p.1) :
    0 ≤ k.productLaplacian l (fun z => Real.exp (α*z.2) * W z.1) p := by
  rw [k.productLaplacian_exp reg hl]
  apply mul_nonneg (Real.exp_pos _).le
  calc
    0 = 2/l^2 * (-(α^2 * l^2 / 2) * W p.1) + α^2 * W p.1 := by field_simp; ring
    _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_left bound (by positivity)) _

end Potential
end Kahler.ComplexCover
