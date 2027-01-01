module

public import Kahler.DDbarFundamental
public import Kahler.Dbar.DolbeaultPrimitive
public import Kahler.FormPotential
import Kahler.RealOneFormPrimitive
import Kahler.PrimitiveJump
import Mathlib.Tactic.LinearCombination

/-! # From a real primitive to local Kähler potentials

Exactness is stated for a global real one-form in coordinates. On each
small open set subtract dᶜf from this primitive and integrate the closed
remainder. This fixes the imaginary part of a local complex potential
up to a constant.
-/
@[expose] public section
namespace Kahler.ComplexCover.Form
open Set ComplexCoordinates ComplexHessian
open PotentialChart (complexify)
open scoped ContDiff

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} {T : a.Form}
local notation "W" => (ι → ℂ)

/-- A witness of de Rham exactness of the real fundamental form.
The change law is the pullback of a real covector on the base. -/
structure DeRhamPrimitive (T : a.Form) where
  α : κ → W → W →L[ℝ] ℝ
  smooth : ∀ i, ContDiffOn ℝ ∞ (α i) (a.e i).source
  change : ∀ i j y, y ∈ (a.e i).source → a.e i y ∈ (a.e j).target → ∀ v,
    α i y v = α j (a.tr i j y) (fderiv ℝ (a.tr i j) y v)
  exterior : ∀ i y, y ∈ (a.e i).source → ∀ v w,
    fderiv ℝ (α i) y v w - fderiv ℝ (α i) y w v = fundamental (T.coeff i y) ![v,w]

namespace DeRhamPrimitive
variable (p : T.DeRhamPrimitive)

/-- A local decomposition α = dg + dᶜf, with the prescribed Hessian. -/
theorem decompose (hT : a.LocalGram T.coeff) (i : κ) (y : W) (hy : y ∈ (a.e i).source) :
    ∃ (U : Set W) (f g : W → ℝ), IsOpen U ∧ y ∈ U ∧ U ⊆ (a.e i).source ∧
      ContDiffOn ℝ ∞ f U ∧ ContDiffOn ℝ ∞ g U ∧
      EqOn (gram X Y (complexify f)) (T.coeff i) U ∧
      ∀ z ∈ U, ∀ v, fderiv ℝ g z v - fderiv ℝ f z (Complex.I • v) / 2 = p.α i z v := by
  obtain ⟨V,f,op,mem,sub,hf,eq⟩ := hT i y hy
  have ha := (p.smooth i).mono sub
  have hd := dc_smooth hf op
  have closed (z) (hz : z ∈ V) (v w : W) :
      fderiv ℝ (p.α i - dc f) z v w = fderiv ℝ (p.α i - dc f) z w v := by
    have da := (ha.contDiffAt (op.mem_nhds hz)).differentiableAt (by simp)
    have dd := (hd.contDiffAt (op.mem_nhds hz)).differentiableAt (by simp)
    have e := p.exterior i z (sub hz) v w
    rw [← eq hz, fundamental_gram ((hf.contDiffAt (op.mem_nhds hz)).of_le (by simp))] at e
    rw [fderiv_sub da dd]
    change fderiv ℝ (p.α i) z v w - fderiv ℝ (dc f) z v w =
      fderiv ℝ (p.α i) z w v - fderiv ℝ (dc f) z w v
    linear_combination e
  obtain ⟨U,g,op',mem',sub',hg,dg⟩ :=
    exists_local_real_primitive op mem (ha.sub hd) closed
  refine ⟨U,f,g,op',mem',sub'.trans sub,hf.mono sub',hg,eq.mono sub',?_⟩
  intro z hz v
  rw [(dg z hz).fderiv]
  change p.α i z v - dc f z v - _ = _
  rw [dc_apply, neg_div, sub_neg_eq_add, add_sub_cancel_right]

/-- The decomposition yields complex potentials with holomorphic jumps.
No finiteness of the atlas or positivity of the form is used. -/
theorem dolbeault_of_decomposition (f g : κ → W → ℝ)
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) (a.e i).source)
    (hg : ∀ i, ContDiffOn ℝ ∞ (g i) (a.e i).source)
    (eq : ∀ i, EqOn (gram X Y (complexify (f i))) (T.coeff i) (a.e i).source)
    (split : ∀ i z, z ∈ (a.e i).source → ∀ v,
      fderiv ℝ (g i) z v - fderiv ℝ (f i) z (Complex.I • v) / 2 = p.α i z v) :
    Nonempty T.DolbeaultPrimitive := by
  refine ⟨⟨fun i z => (f i z : ℂ) - 2 * Complex.I * (g i z : ℂ),?_,?_,?_⟩⟩
  · intro i
    exact ((Complex.ofRealCLM.contDiff.comp_contDiffOn (hf i)).sub
      (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn (hg i)))).of_le (by simp)
  · intro i y hy
    have re : Complex.re ∘ (fun z => (f i z : ℂ) - 2 * Complex.I * (g i z : ℂ)) = f i := by
      funext z
      simp
    rw [re, eq i hy]
  · intro i j y hi hj
    have s := (a.e i).open_source.mem_nhds hi
    have t := (a.e j).open_source.mem_nhds (a.tr_mem hj)
    apply primitive_jump (φ := a.tr i j) ((a.transition i j y hi hj).differentiableAt (by simp))
      (((hf i).contDiffAt s).differentiableAt (by simp))
      (((hg i).contDiffAt s).differentiableAt (by simp))
      (((hf j).contDiffAt t).differentiableAt (by simp))
      (((hg j).contDiffAt t).differentiableAt (by simp))
    intro v
    rw [split i y hi, split j _ (a.tr_mem hj), p.change i j y hi hj]

end DeRhamPrimitive
end Kahler.ComplexCover.Form
