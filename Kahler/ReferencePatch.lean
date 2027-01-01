module

public import Kahler.PatchComparison
public import Kahler.AtlasScalar
import Mathlib.Tactic.Ring

/-! # Uniform first derivative in a reference-normal chart

When the target frame is orthonormal for the reference metric, estimating
each row separately loses a factor of the dimension. Duality gives the
operator bound directly. Thus the same C₁ works for both kinds of frame.
-/
@[expose] public section
noncomputable section
namespace Kahler.CompactPatch
open Matrix ComplexHessian ScalarHessian MatrixCalculus MeasureTheory
open scoped ComplexOrder Manifold ContDiff

variable {ι : Type*} [Fintype ι] {M : ℝ}

private theorem length_sq (v : ι → ℂ) : (star v ⬝ᵥ v).re = ∑ i, ‖v i‖^2 := by
  simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def,
    Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- A bound for Bᴴ also holds for B. This proof includes the zero vector. -/
theorem dual_bound (B : Matrix ι ι ℂ)
    (h : ∀ u, ∑ i, ‖(Bᴴ *ᵥ u) i‖^2 ≤ M^2 * ∑ i, ‖u i‖^2) (v : ι → ℂ) :
    ∑ i, ‖(B *ᵥ v) i‖^2 ≤ M^2 * ∑ i, ‖v i‖^2 := by
  let u := B *ᵥ v
  have hn : 0 ≤ ∑ i, ‖u i‖^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases hn.eq_or_lt with hz | hp
  · exact hz.ge.trans (mul_nonneg (sq_nonneg M) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have he : star u ⬝ᵥ u = star (Bᴴ *ᵥ u) ⬝ᵥ v := by
    rw [star_mulVec Bᴴ, conjTranspose_conjTranspose, ← dotProduct_mulVec]
  have hd : ∑ i, ‖u i‖^2 ≤ ∑ i, ‖(Bᴴ *ᵥ u) i‖ * ‖v i‖ := by
    rw [← length_sq, he]
    apply (Complex.re_le_norm _).trans
    simpa only [dotProduct, Pi.star_apply, norm_mul, norm_star] using
      norm_sum_le (s := Finset.univ) (f := fun i => star (Bᴴ *ᵥ u) i * v i)
  have hs := (pow_le_pow_left₀ hn hd 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
  have h₁ := mul_le_mul_of_nonneg_right (h u)
    (Finset.sum_nonneg (s := Finset.univ) fun i _ => sq_nonneg ‖v i‖)
  apply le_of_mul_le_mul_left _ hp
  rw [← sq, mul_left_comm]
  exact hs.trans (h₁.trans_eq (mul_assoc _ _ _))

/-- A lower bound for a single fixed reference matrix controls the
change of covectors into every frame making it the identity. -/
theorem reference_covector [DecidableEq ι] {B G : Matrix ι ι ℂ}
    (lower : (((M^2 : ℝ) : ℂ) • G - 1).PosSemidef)
    (change : B * G * Bᴴ = 1) (v : ι → ℂ) :
    ∑ i, ‖(B *ᵥ v) i‖^2 ≤ M^2 * ∑ i, ‖v i‖^2 := by
  refine dual_bound B (fun u => ?_) v
  have h := (lower.mul_mul_conjTranspose_same B).dotProduct_mulVec_nonneg u
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, change,
    mul_one, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, ← mulVec_mulVec, dotProduct_mulVec,
    ← conjTranspose_conjTranspose B, ← star_mulVec] at h
  have e := (Complex.nonneg_iff.mp h).1
  simpa only [Complex.sub_re, Complex.re_ofReal_mul, conjTranspose_conjTranspose,
    length_sq, sub_nonneg] using e

/-- The reference gradient needs no moving trace factor. -/
theorem reference_scaled [DecidableEq ι] {B G : Matrix ι ι ℂ} {L N r : ℝ} {v : ι → ℂ}
    (lower : (((M^2 : ℝ) : ℂ) • G - 1).PosSemidef) (one : B * G * Bᴴ = 1)
    (hv : ∀ j, ‖v j‖ ≤ N * L) (hn : 0 ≤ N) (hr : N < 1/r) :
    ∑ i, ‖(B *ᵥ v) i‖^2 ≤ (comparisonCost (Fintype.card ι) L M / r)^2 := by
  have hs := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
    pow_le_pow_left₀ (norm_nonneg _) (hv j) 2
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  let D := comparisonCost (Fintype.card ι) L M
  have hd : 0 ≤ D := comparisonCost_nonneg _ _ _
  refine (reference_covector lower one v).trans
    ((mul_le_mul_of_nonneg_left hs (sq_nonneg _)).trans ?_)
  refine le_trans (b := (D * N)^2) ?_
    (pow_le_pow_left₀ (mul_nonneg hd hn)
      ((mul_le_mul_of_nonneg_left hr.le hd).trans_eq (by ring)) 2)
  rw [mul_pow D, show D^2 = _ from comparisonCost_sq (Fintype.card ι) L M]
  exact le_of_eq (by ring)

variable {κ V H E X : Type*} [DecidableEq ι] [Fintype κ]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [MetricSpace X] [MeasurableSpace X] [ChartedSpace H X] {I : ModelWithCorners ℝ V H}
  {μ : Measure X} {ν : Measure V} {s : X → NormalPair ι E}
  {atlas : PotentialAtlas κ μ ν s} {A : κ → CompactPatch I X} {L r : ℝ}

/-- The reference metric of the fixed charts is bounded below on the
compact pieces. The moving metric is unrestricted. -/
structure Reference (A : κ → CompactPatch I X) (atlas : PotentialAtlas κ μ ν s)
    (L M : ℝ) : Prop where
  cover : ∀ x, ∃ i y, y ∈ (A i).carrier ∧ (atlas.chart i).param y = x
  inside : ∀ i, (A i).carrier ⊆ (atlas.chart i).U
  same : ∀ i, (atlas.chart i).param = (A i).param
  left : ∀ i j, ‖(atlas.chart i).X j‖ ≤ L
  right : ∀ i j, ‖(atlas.chart i).Y j‖ ≤ L
  lower : ∀ i, ∀ y ∈ (A i).carrier,
    (((M^2 : ℝ) : ℂ) • (atlas.chart i).g₀ y - 1).PosSemidef

/-- Use the forward differential change from the scalar Green test.
Inverting it is a pointwise operation and entails no coordinate loss. -/
theorem Reference.gradient (h : Reference A atlas L M)
    {f : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯} {F : X → E → ℂ} (hf : atlas.Scalar (⇑f) F)
    (hr : seminorm A f < 1/r) (x : X) :
    ((s x).normSq (F x) (s x).x).re ≤ (comparisonCost (Fintype.card ι) L M / r)^2 := by
  obtain ⟨i, y, hy, rfl⟩ := h.cover x
  let c := atlas.chart i
  let z := c.param y
  let m := c.change y (h.inside i hy)
  let B := m.A⁻¹
  let v := grad c.X c.Y (c.pull (⇑f)) y
  have left : B * m.A = 1 := Matrix.nonsing_inv_mul _ m.unit
  have co : c.g₀ y = m.A * (s z).g₀ (s z).x * m.Aᴴ := m.background
  have one : B * c.g₀ y * Bᴴ = 1 := (reverse_congruence left co).symm.trans (s z).base
  have dh : v = m.A *ᵥ grad (s z).X (s z).Y (F z) (s z).x := (hf.change i y (h.inside i hy)).du
  have eq : B *ᵥ v = grad (s z).X (s z).Y (F z) (s z).x := by
    rw [dh, mulVec_mulVec, left, one_mulVec]
  have hv (j : ι) : ‖v j‖ ≤ seminorm A f * L := by
    change ‖dz (c.X j) (c.Y j) (fun p => ((f (c.param p)) : ℂ)) y‖ ≤ _
    rw [show c.param = (A i).param from h.same i]
    exact dz_le A f i hy (h.left i j) (h.right i j)
  rw [(s z).normSq_re]
  change ∑ j, ‖grad (s z).X (s z).Y (F z) (s z).x j‖^2 ≤ _
  rw [← eq]
  exact reference_scaled (h.lower i y hy) one hv (apply_nonneg _ _) hr

end Kahler.CompactPatch
