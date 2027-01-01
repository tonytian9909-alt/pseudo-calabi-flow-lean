module

public import Kahler.SmoothJet
public import Kahler.HolderSpaces.LittleAlgebra
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.NormNum

/-! # Hessian of a cutoff product

The commutator with multiplication by a fixed cutoff depends continuously
and linearly on the value and first derivative on the compact set.
-/
@[expose] public section
noncomputable section
namespace Kahler.Little
open ContinuousLinearMap Set Filter
open scoped Topology

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {χ f : W → ℝ}

theorem fderiv_fderiv_mul {x : W} (hc : ContDiffAt ℝ 2 χ x) (hf : ContDiffAt ℝ 2 f x) :
    fderiv ℝ (fderiv ℝ (χ * f)) x = χ x • fderiv ℝ (fderiv ℝ f) x +
      (f x • fderiv ℝ (fderiv ℝ χ) x +
        ((fderiv ℝ χ x).smulRight (fderiv ℝ f x) + (fderiv ℝ f x).smulRight (fderiv ℝ χ x))) := by
  have e : fderiv ℝ (χ * f) =ᶠ[𝓝 x] χ • fderiv ℝ f + f • fderiv ℝ χ := by
    filter_upwards [hc.eventually (by simp), hf.eventually (by simp)] with y a b
    exact fderiv_mul (a.differentiableAt (by norm_num)) (b.differentiableAt (by norm_num))
  have a := hc.differentiableAt (by norm_num)
  have b := hf.differentiableAt (by norm_num)
  have dχ := (hc.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have df := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [e.fderiv_eq, fderiv_add (a.smul df) (b.smul dχ), fderiv_smul a df, fderiv_smul b dχ]
  ac_rfl

local notation "Dual" => (W →L[ℝ] ℝ)
local notation "Hess" => (W →L[ℝ] W →L[ℝ] ℝ)
variable {K : Set W} [CompactSpace ↥K] {β : ℝ}

local instance : NormedAddCommGroup Hess := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ Hess := ContinuousLinearMap.toNormedSpace

/-- The lower order terms are bounded on the product of two little Hölder spaces.
The input data need only agree with the classical first jet on `K`. -/
theorem hessian_commutator (hb : 0 < β) (lt : β < 1) (smooth : ContDiff ℝ 3 χ) :
    ∃ L : (Space β ↥K ℝ × Space β ↥K Dual) →L[ℝ] Space β ↥K Hess,
      ∀ (f : W → ℝ) (p : Space β ↥K ℝ) (q : Space β ↥K Dual),
        (∀ x : K, ev x p = f x) → (∀ x : K, ev x q = fderiv ℝ f x.val) →
        ∀ x : K, ContDiffAt ℝ 2 f x.val →
          fderiv ℝ (fderiv ℝ (χ * f)) x.val =
            χ x • fderiv ℝ (fderiv ℝ f) x.val + ev x (L (p,q)) := by
  have hk : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  let j := Jet.ofContDiff hb lt hk isOpen_univ (subset_univ K) smooth.contDiffOn
  let prod : Dual →L[ℝ] Dual →L[ℝ] Hess := StrongDual.smulRightL ℝ W Dual
  let cross := bilinear prod (Jet.first j) + bilinear prod.flip (Jet.first j)
  let val : Space β ↥K ℝ →L[ℝ] Space β ↥K Hess :=
    bilinear (lsmul ℝ ℝ).flip (Jet.second j)
  refine ⟨val.coprod cross, ?_⟩
  intro f p q hp hq x hx
  rw [fderiv_fderiv_mul (smooth.contDiffAt.of_le (by norm_num)) hx]
  simp only [coprod_apply, add_apply, val, cross, flip_apply, map_add, ev_bilinear, hp, hq,
    j, Jet.first_ofContDiff, Jet.second_ofContDiff, lsmul_apply]
  rfl

end Kahler.Little
