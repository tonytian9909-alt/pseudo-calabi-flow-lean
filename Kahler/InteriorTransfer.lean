module

public import Kahler.InteriorCoordinates
public import Kahler.InteriorBalls

/-! # The real interior estimate in a complex coordinate space

Both changes of variable use the same pushforward of Haar measure.
Symmetrization affects neither the quadratic symbol nor its value on
the second derivative of a real C² function.
-/
@[expose] public section
noncomputable section
namespace Kahler.Schauder
open Set MeasureTheory ComplexHessian
open scoped Matrix.Norms.Operator

variable {d : ℕ} {p : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "R" => EuclideanSpace ℝ (Fin d)

theorem matrixOperator_transform (e : R ≃L[ℝ] E) (A : E → Hess E →L[ℝ] ℝ)
    {u : E → ℝ} {x : R} (reg : ContDiffAt ℝ 2 u (e x)) :
    matrixOperator (matrixCoeff (transform e A x)) (fderiv ℝ (fderiv ℝ (u ∘ e)) x) =
      A (e x) (fderiv ℝ (fderiv ℝ u) (e x)) := by
  rw [matrixOperator_apply, ← apply_eq_matrixCoeff _ _
    ((reg.comp x e.contDiff.contDiffAt).isSymmSndFDerivAt (by norm_num)),
    second_linear_at e reg, transform, ContinuousLinearMap.comp_apply, pullHess_inverse]

/-- Transfer a specified constant. The cost depends on the change of
coordinates and the exponent alone, so it is the same for all operators. -/
theorem InteriorMomentAt.of_equiv [MeasurableSpace E] [BorelSpace E]
    (hp : 0 ≤ p) (e : R ≃L[ℝ] E) (ν : Measure E) [ν.IsAddHaarMeasure]
    {U V : Set E} (ho : IsOpen U) (hc : IsCompact (closure U)) (op : IsOpen V)
    (sub : closure U ⊆ V) {A : E → Hess E →L[ℝ] ℝ} {C : ℝ}
    (est : InteriorMomentAt (ν.map e.symm) p (e ⁻¹' U) (e ⁻¹' V)
      (fun y => matrixOperator (matrixCoeff (transform e A y))) C) :
    InteriorMomentAt ν p U V A (jetCost e ^ p * C) := by
  intro u reg
  have pre : closure (e ⁻¹' V) = e ⁻¹' closure V :=
    (e.toHomeomorph.preimage_closure V).symm
  have nk : 0 ≤ jetCost e := le_max_of_le_left (norm_nonneg _)
  have sm (x) (hx : x ∈ closure (e ⁻¹' V)) : ContDiffAt ℝ 2 (u ∘ e) x :=
    (reg _ (pre.subset hx)).comp x e.contDiff.contDiffAt
  have val := est (u ∘ e) sm
  have emb : MeasurableEmbedding e.symm := e.symm.toHomeomorph.measurableEmbedding
  have set_eq (D : Set E) : e.symm ⁻¹' (e ⁻¹' D) = D := by ext; simp
  rw [emb.setIntegral_map, emb.setIntegral_map, emb.setIntegral_map,
    set_eq U, set_eq V] at val
  simp only [Function.comp_apply, e.apply_symm_apply] at val
  have source :
      (∫ y in V, |matrixOperator (matrixCoeff (transform e A (e.symm y)))
        (fderiv ℝ (fderiv ℝ (u ∘ e)) (e.symm y))| ^ p ∂ν) =
      ∫ y in V, |A y (fderiv ℝ (fderiv ℝ u) y)| ^ p ∂ν := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem op.measurableSet] with y hy
    have r : ContDiffAt ℝ 2 u (e (e.symm y)) := by
      rw [e.apply_symm_apply]; exact reg y (subset_closure hy)
    rw [matrixOperator_transform e A r, e.apply_symm_apply]
  rw [source] at val
  have cont : ContinuousOn (fun y => derivativePair (u ∘ e) (e.symm y)) (closure U) := by
    intro y hy
    have dy := sm (e.symm y) (by rw [pre]; simpa using subset_closure (sub hy))
    exact ((continuousAt_derivativePair dy).comp e.symm.continuousAt).continuousWithinAt
  have int : IntegrableOn (fun y => ‖derivativePair (u ∘ e) (e.symm y)‖ ^ p) U ν :=
    ((cont.norm.rpow_const (p := p) (fun _ _ => .inr hp)).integrableOn_compact
    hc).mono_set (subset_closure (s := U))
  rw [mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left val (Real.rpow_nonneg nk p))
  rw [← integral_const_mul]
  apply integral_mono_of_nonneg (ae_of_all _ fun _ => Real.rpow_nonneg (norm_nonneg _) _)
    (int.const_mul _)
  filter_upwards [ae_restrict_mem ho.measurableSet] with y hy
  have r : ContDiffAt ℝ 2 u (e (e.symm y)) := by
    rw [e.apply_symm_apply]; exact reg y (subset_closure (sub (subset_closure hy)))
  have b := norm_derivativePair e r
  rw [e.apply_symm_apply] at b
  rw [← Real.mul_rpow nk (norm_nonneg _)]
  exact Real.rpow_le_rpow (norm_nonneg _) b hp

theorem GilbargTrudinger.of_equiv [MeasurableSpace E] [BorelSpace E]
    (ref : GilbargTrudinger d p) (hd : 0 < d) (hp : 1 < p) (e : R ≃L[ℝ] E)
    (ν : Measure E) [ν.IsAddHaarMeasure] {U V : Set E} (ho : IsOpen U)
    (hc : IsCompact (closure U)) (op : IsOpen V) (compact : IsCompact (closure V))
    (sub : closure U ⊆ V) {A : E → Hess E →L[ℝ] ℝ} (ca : ContinuousOn A (closure V))
    {c : ℝ} (h : 0 < c)
    (ell : ∀ x ∈ closure V, ∀ ξ : E →L[ℝ] ℝ, c * ‖ξ‖^2 ≤ A x (ξ.smulRight ξ)) :
    InteriorMoment ν p U V A := by
  let m := ν.map e.symm
  let : m.IsAddHaarMeasure := e.symm.isAddHaarMeasure_map ν
  have pre (D : Set E) : closure (e ⁻¹' D) = e ⁻¹' closure D :=
    (e.toHomeomorph.preimage_closure D).symm
  have cp (D : Set E) (hD : IsCompact (closure D)) : IsCompact (closure (e ⁻¹' D)) := by
    rw [pre]
    exact e.toHomeomorph.isCompact_preimage.mpr hD
  have inc : closure (e ⁻¹' U) ⊆ e ⁻¹' V := (pre U).subset.trans (preimage_mono sub)
  have ct : ContinuousOn (transform e A) (closure (e ⁻¹' V)) := by
    rw [pre]
    exact (ca.comp e.continuous.continuousOn (mapsTo_preimage _ _)).clm_comp continuousOn_const
  obtain ⟨l,hl,low⟩ := transform_lower e h ell
  rw [← pre] at low
  obtain ⟨C,hC,est⟩ := ref.interior hd hp m (ho.preimage e.continuous)
    (cp U hc) (op.preimage e.continuous) (cp V compact) inc
    (interiorMatrix_of_symbol (cp V compact) ct hl low)
  have nk : 0 ≤ jetCost e := le_max_of_le_left (norm_nonneg _)
  exact ⟨_,mul_nonneg (Real.rpow_nonneg nk _) hC,
    est.of_equiv (zero_le_one.trans hp.le) e ν ho hc op sub⟩

end Kahler.Schauder
