module

public import Mathlib.Analysis.Matrix.PosDef

/-! # Uniform bounds for Hermitian forms on compact sets

The Rayleigh quotient is invariant under rescaling a nonzero vector.
Bounding it on the unit sphere works with any choice of auxiliary norm
and permits empty compact sets and dimension zero.
-/
@[expose] public section
namespace Kahler.MatrixCalculus
open Matrix Set
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι]

/-- An absolute bound on the real quadratic form gives both matrix inequalities. -/
theorem form_bounds_of_quadratic {G H : Matrix ι ι ℂ} {D : ℝ}
    (hg : G.IsHermitian) (hh : H.IsHermitian)
    (h : ∀ v : ι → ℂ, |(star v ⬝ᵥ H *ᵥ v).re| ≤ D * (star v ⬝ᵥ G *ᵥ v).re) :
    (H + (D : ℂ) • G).PosSemidef ∧ ((D : ℂ) • G - H).PosSemidef := by
  have g := isHermitian_iff_im_dotProduct_mulVec_eq_zero_of_complex.mp hg
  have r := isHermitian_iff_im_dotProduct_mulVec_eq_zero_of_complex.mp hh
  constructor <;> apply posSemidef_iff_dotProduct_mulVec_of_complex.mpr <;> intro v
  · rw [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
      Complex.nonneg_iff, Complex.add_re, Complex.add_im, Complex.re_ofReal_mul,
      Complex.im_ofReal_mul, g v, r v, mul_zero, add_zero]
    exact ⟨neg_le_iff_add_nonneg.mp (abs_le.mp (h v)).1, rfl⟩
  · rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      Complex.nonneg_iff, Complex.sub_re, Complex.sub_im, Complex.re_ofReal_mul,
      Complex.im_ofReal_mul, g v, r v, mul_zero, sub_zero]
    exact ⟨sub_nonneg.mpr (abs_le.mp (h v)).2, rfl⟩

/-- Uniform two-sided domination of a continuous Hermitian form by a
positive definite one. The auxiliary sphere uses the coordinate norm. -/
theorem compact_form_bounds {E : Type*} [TopologicalSpace E] {K : Set E}
    {G H : E → Matrix ι ι ℂ} (hc : IsCompact K)
    (cg : ContinuousOn G K) (ch : ContinuousOn H K)
    (hg : ∀ y ∈ K, (G y).PosDef) (hh : ∀ y ∈ K, (H y).IsHermitian) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ D : ℝ, C ≤ D → ∀ y ∈ K,
      (H y + (D : ℂ) • G y).PosSemidef ∧ ((D : ℂ) • G y - H y).PosSemidef := by
  let S := Metric.sphere (0 : ι → ℂ) 1
  let : CompactSpace K := isCompact_iff_compactSpace.mp hc
  let : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let q (A : E → Matrix ι ι ℂ) (p : K × S) : ℝ :=
    (star p.2.val ⬝ᵥ A p.1.val *ᵥ p.2.val).re
  have cq (A : E → Matrix ι ι ℂ) (ha : ContinuousOn A K) : Continuous (q A) := by
    have v : Continuous (fun p : K × S => p.2.val) := continuous_subtypeVal.comp continuous_snd
    have g : Continuous (fun p : K × S => A p.1.val) :=
      (continuousOn_iff_continuous_domRestrict.mp ha).comp continuous_fst
    exact (v.star.dotProduct (g.matrix_mulVec v)).re
  have nz (p : K × S) : q G p ≠ 0 := by
    have h : p.2.val ≠ 0 := norm_ne_zero_iff.mp
      ((mem_sphere_zero_iff_norm.mp p.2.property).trans_ne one_ne_zero)
    exact (Complex.pos_iff.mp ((hg _ p.1.property).dotProduct_mulVec_pos h)).1.ne'
  obtain ⟨R, hR⟩ := isCompact_univ.bddAbove_image
    (((cq H ch).abs.div (cq G cg) nz).continuousOn)
  refine ⟨max R 0, le_max_right _ _, fun D hd y hy =>
    form_bounds_of_quadratic (hg y hy).isHermitian (hh y hy) fun v => ?_⟩
  by_cases hv : v = 0
  · simp [hv]
  have hn : 0 < ‖v‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hv)
  have hu : ‖v‖⁻¹ • v ∈ S :=
    mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜 := ℝ) hv)
  let p : K × S := (⟨y, hy⟩, ⟨_, hu⟩)
  have h : |q H p| / q G p ≤ D :=
    (hR (Set.mem_image_of_mem _ (Set.mem_univ p))).trans ((le_max_left _ _).trans hd)
  simp only [q, p, star_smul, star_trivial, mulVec_smul, smul_dotProduct, dotProduct_smul,
    Complex.smul_re, smul_eq_mul, abs_mul, abs_of_pos hn, mul_div_mul_left _ _ hn.ne'] at h
  exact (div_le_iff₀ (Complex.pos_iff.mp ((hg y hy).dotProduct_mulVec_pos hv)).1).mp h

/-- Transport both inequalities through the same congruence. -/
theorem form_bounds_congruence {A G H G' H' : Matrix ι ι ℂ} {D : ℝ}
    (hg : G' = A * G * Aᴴ) (hh : H' = A * H * Aᴴ)
    (h : (H + (D : ℂ) • G).PosSemidef ∧ ((D : ℂ) • G - H).PosSemidef) :
    (H' + (D : ℂ) • G').PosSemidef ∧ ((D : ℂ) • G' - H').PosSemidef := by
  have l := h.1.mul_mul_conjTranspose_same A
  have u := h.2.mul_mul_conjTranspose_same A
  rw [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, ← hg, ← hh] at l
  rw [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, ← hg, ← hh] at u
  exact ⟨l, u⟩

end Kahler.MatrixCalculus
