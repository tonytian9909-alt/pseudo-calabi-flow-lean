module

public import Kahler.MongeAmpere.AffineMA
public import Kahler.ClosedForm
public import Kahler.HolomorphicAtlas
public import Kahler.MongeAmpere.PositiveSlopeDeterminant
import Kahler.RealDifferential
import Kahler.RechartDescent

/-! # Yau's positive-slope equation in complex coordinates

The only external assertion is the existence part of Yau (1978), §6,
Lemma 2, p. 378. The complex matrix of the background is the coefficient
of the positive closed form. The real scalar functions use the same
atlas as the complex manifold. Neither a reference measure nor
normalization of the potential occurs here.
-/
@[expose] public section
namespace Kahler.ComplexCover
open scoped ComplexOrder ContDiff Manifold

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} {b : a.Potential}

/-- Existence for an arbitrary smooth real forcing and a positive slope.
No uniqueness, a priori bounds or regularity of a family are assumed. -/
def Form.YauEquation (G : a.Form) : Prop :=
  letI := a.realAtlas
  CompactSpace M → T2Space M → ConnectedSpace M →
  IsManifold 𝓘(ℂ, ι → ℂ) ∞ M → 0 < Fintype.card ι → G.IsKahler →
    ∀ F : M → ℝ, ContMDiff 𝓘(ℝ, ι → ℂ) 𝓘(ℝ) ∞ F → ∀ k : ℝ, 0 < k →
      ∃ ψ : M → ℝ, ContMDiff 𝓘(ℝ, ι → ℂ) 𝓘(ℝ) ∞ ψ ∧
        (∀ i y, y ∈ (a.e i).source → (G.coeff i y + a.hessian ψ i y).PosDef) ∧
        ∀ i y, y ∈ (a.e i).source →
          (G.coeff i y + a.hessian ψ i y).det =
            (Real.exp (k * ψ (a.e i y) + F (a.e i y)) : ℂ) * (G.coeff i y).det

/-- Recover the perturbed metric on the given cover, retaining the
original forcing in the determinant equation. -/
theorem Form.YauEquation.solution [CompactSpace M] [T2Space M] [ConnectedSpace M]
    (ref : (Form.metric b).YauEquation) (hn : 0 < Fintype.card ι) (hb : b.Smooth)
    {F : M → ℝ} (hF : a.SmoothScalar F) {k : ℝ} (hk : 0 < k) :
    ∃ (v : a.Potential) (ψ : M → ℝ), a.SmoothScalar ψ ∧ b.Represents v ψ ∧
      ∀ i y, y ∈ (a.e i).source →
        (b.metric i y + a.hessian ψ i y).det =
          (Real.exp (k * ψ (a.e i y) + F (a.e i y)) : ℂ) * (b.metric i y).det := by
  let := a.realAtlas
  have kahler := (Form.locallyKahler_metric hb).isKahler
  obtain ⟨ψ,sm,pos,eq⟩ := ref inferInstance inferInstance inferInstance a.complexAtlas_smooth
    hn kahler F (contMDiff_of_charts hF) k hk
  have smooth : a.SmoothScalar ψ :=
    fun i => contMDiffOn_iff_contDiffOn.mp (sm.comp_contMDiffOn (a.contMDiffOn_param_smooth i))
  obtain ⟨v,rep⟩ := (b.admissible_iff (f := ψ)).mpr
    ⟨fun i => (smooth i).of_le (by simp),pos⟩
  exact ⟨v,ψ,smooth,rep,eq⟩

/-- The old potential or obstacle need only be smooth. -/
theorem Form.YauEquation.affine [CompactSpace M] [T2Space M] [ConnectedSpace M]
    (ref : (Form.metric b).YauEquation) (hn : 0 < Fintype.card ι) (hb : b.Smooth) :
    b.AffineMA := by
  intro f hf β hβ
  obtain ⟨v,ψ,smooth,rep,eq⟩ := ref.solution hn hb (F := fun x => -(β * f x))
    (fun i => (contDiffOn_const.mul (hf i)).neg) hβ
  refine ⟨v,ψ,smooth,rep,rep.ratio_eq_iff_det.mpr ?_⟩
  intro i y hy
  rw [mul_sub, sub_eq_add_neg]
  exact eq i y hy

/-- Reversing the change of forcing checks that centring keeps every
smooth right-hand side when the slope is positive. -/
theorem Potential.AffineMA.yauEquation (solve : b.AffineMA) : (Form.metric b).YauEquation := by
  let := a.realAtlas
  intro _ _ _ _ _ _ F sm k hk
  have hF : a.SmoothScalar F :=
    fun i => contMDiffOn_iff_contDiffOn.mp (sm.comp_contMDiffOn (a.contMDiffOn_param_smooth i))
  obtain ⟨v,ψ,smooth,rep,eq⟩ := solve (fun x => -(k⁻¹ * F x))
    (fun i => (contDiffOn_const.mul (hF i)).neg) k hk
  refine ⟨ψ,contMDiff_of_charts smooth,(b.admissible_iff.mp ⟨v,rep⟩).2,?_⟩
  apply (rep.ratio_eq_iff_det (R := fun x => k * ψ x + F x)).mp
  intro x
  rw [eq, sub_neg_eq_add, mul_add, mul_inv_cancel_left₀ hk.ne']

end Kahler.ComplexCover
