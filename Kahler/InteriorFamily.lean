module

public import Kahler.InteriorComponents
public import Kahler.InteriorTransfer
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.Positivity

/-! # Uniform interior estimates for a path of positive Hermitian forms

The coefficient field is continuous on a compact product. Both the
real coordinate identification and the Haar normalization are fixed
for the entire path. No differentiability in the parameter is used.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Set Schauder ComplexHessian
open scoped Matrix.Norms.Operator ComplexOrder

variable {d : ℕ} {q : ℝ} {I : Set ℝ}
local notation "R" => EuclideanSpace ℝ (Fin d)

section Transfer
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A single constant for every parameter and every test function.
The covector bound may depend on the parameter. -/
theorem Schauder.UniformRealInteriorLp.of_equiv (ref : UniformRealInteriorLp d q)
    (hd : 0 < d) (hq : 1 < q) (e : R ≃L[ℝ] E) (ν : Measure E) [ν.IsAddHaarMeasure]
    (hI : IsCompact I) {U V : Set E} (ho : IsOpen U) (hc : IsCompact (closure U))
    (op : IsOpen V) (compact : IsCompact (closure V)) (sub : closure U ⊆ V)
    {A : ℝ → E → Hess E →L[ℝ] ℝ} (ca : ContinuousOn (Function.uncurry A) (I ×ˢ closure V))
    (ell : ∀ t ∈ I, ∃ c : ℝ, 0 < c ∧ ∀ x ∈ closure V, ∀ ξ : E →L[ℝ] ℝ,
      c * ‖ξ‖^2 ≤ A t x (ξ.smulRight ξ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ I, InteriorMomentAt ν q U V (A t) C := by
  let m := ν.map e.symm
  let : m.IsAddHaarMeasure := e.symm.isAddHaarMeasure_map ν
  have pre (D : Set E) : closure (e ⁻¹' D) = e ⁻¹' closure D :=
    (e.toHomeomorph.preimage_closure D).symm
  have cp (D : Set E) (hD : IsCompact (closure D)) : IsCompact (closure (e ⁻¹' D)) := by
    rw [pre]
    exact e.toHomeomorph.isCompact_preimage.mpr hD
  have inc : closure (e ⁻¹' U) ⊆ e ⁻¹' V := (pre U).subset.trans (preimage_mono sub)
  let B (t : ℝ) := transform e (A t)
  let a (t : ℝ) (x : R) := matrixCoeff (B t x)
  have ct : ContinuousOn (Function.uncurry B) (I ×ˢ closure (e ⁻¹' V)) := by
    rw [pre]
    have maps : MapsTo (fun z : ℝ × R => (z.1, e z.2))
        (I ×ˢ (e ⁻¹' closure V)) (I ×ˢ closure V) := fun _ hz => ⟨hz.1,hz.2⟩
    exact (ca.comp (continuous_fst.prodMk (e.continuous.comp continuous_snd)).continuousOn
      maps).clm_comp continuousOn_const
  have mat (t : ℝ) (ht : t ∈ I) : InteriorMatrix (e ⁻¹' V) (a t) := by
    obtain ⟨c,hc',lower⟩ := ell t ht
    obtain ⟨l,hl,low⟩ := transform_lower e hc' lower
    rw [← pre] at low
    have cb : ContinuousOn (B t) (closure (e ⁻¹' V)) :=
      ct.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hx => ⟨ht,hx⟩)
    exact interiorMatrix_of_symbol (cp V compact) cb hl low
  have coeff (i j : Fin d) : ContinuousOn (fun z : ℝ × R => a z.1 z.2 i j)
      (I ×ˢ closure (e ⁻¹' V)) :=
    ((ct.clm_apply continuousOn_const).add (ct.clm_apply continuousOn_const)).div_const _
  have hq0 := zero_le_one.trans hq.le
  obtain ⟨C,hC,est⟩ := uniform_interior_of_balls (I := I)
    (A := fun t y => matrixOperator (a t y)) hq0 m (ho.preimage e.continuous)
    (cp U hc) (op.preimage e.continuous) (cp V compact) inc
    (ref.moments hd hq hI (op.preimage e.continuous) (cp V compact) mat coeff)
  have nk : 0 ≤ jetCost e := le_max_of_le_left (norm_nonneg _)
  exact ⟨jetCost e ^ q * C, mul_nonneg (Real.rpow_nonneg nk _) hC, fun t ht =>
    InteriorMomentAt.of_equiv hq0 e ν ho hc op sub (est t ht)⟩

end Transfer

namespace ComplexHessian
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "W" => ι → ℂ
local notation "Mat" => Matrix ι ι ℂ

theorem continuousOn_principalSymbol {S : Set (ℝ × W)} {g : ℝ → W → Mat}
    (cg : ContinuousOn (Function.uncurry g) S) (pos : ∀ z ∈ S, (g z.1 z.2).PosDef) :
    ContinuousOn (Function.uncurry fun t x => principalSymbol (g t x)) S :=
  fun z hz => (principalSymbol_contDiffAt (pos z hz)).continuousAt.comp_continuousWithinAt
    (f := Function.uncurry g) (cg z hz)

/-- The only uniform ellipticity and modulus information used here
is a consequence of joint continuity and positivity on a compact set. -/
theorem uniform_interiorMoment (ref : UniformRealInteriorLp (2 * Fintype.card ι) q)
    (hn : 0 < Fintype.card ι) (hq : 1 < q) (ν : Measure W) [ν.IsAddHaarMeasure]
    (hI : IsCompact I) {U V : Set W} (ho : IsOpen U) (hc : IsCompact (closure U))
    (op : IsOpen V) (compact : IsCompact (closure V)) (sub : closure U ⊆ V)
    {g : ℝ → W → Mat} (cg : ContinuousOn (Function.uncurry g) (I ×ˢ closure V))
    (pos : ∀ z ∈ I ×ˢ closure V, (g z.1 z.2).PosDef) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ I, InteriorMomentAt ν q U V
      (fun x => principalSymbol (g t x)) C := by
  let e : EuclideanSpace ℝ (Fin (2 * Fintype.card ι)) ≃L[ℝ] W :=
    ContinuousLinearEquiv.ofFinrankEq (by
      simp [Module.finrank_pi_fintype, Complex.finrank_real_complex, mul_comm])
  obtain ⟨c,hc',ell⟩ := principalSymbol_lower ((hI.prod compact).image_of_continuousOn cg)
    (by rintro _ ⟨z,hz,rfl⟩; exact pos z hz)
  exact ref.of_equiv (by positivity) hq e ν hI ho hc op compact sub
    (continuousOn_principalSymbol cg pos)
    (fun t ht => ⟨c,hc',fun x hx => ell _ (mem_image_of_mem _ (show (t,x) ∈ I ×ˢ closure V
      from ⟨ht,hx⟩))⟩)

end ComplexHessian
end Kahler
