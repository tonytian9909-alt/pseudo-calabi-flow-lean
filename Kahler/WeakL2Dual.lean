module

public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.HahnBanach

/-! # Weak solutions from a bound on pairs of test functions

The tests need only form a linear relation. The estimate makes this relation
the graph of a bounded operator on a possibly nonclosed subspace. We extend
a scalar functional on that subspace without loss, so no density or closed
range hypothesis is needed.
-/
@[expose] public section
namespace Kahler
open MeasureTheory InnerProductSpace
open scoped ComplexConjugate InnerProductSpace

/-- A bounded relation between Hilbert spaces can be transposed against
arbitrary data. No topology on the original index set is involved. -/
theorem exists_weak_adjoint_of_relation {𝕜 H K : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace 𝕜 K]
    (S : Submodule 𝕜 (H × K)) {C : ℝ} (hc : 0 ≤ C)
    (cap : ∀ z ∈ S, ‖z.2‖ ≤ C * ‖z.1‖) (f : K) :
    ∃ u : H, ‖u‖ ≤ C * ‖f‖ ∧ ∀ z ∈ S, ⟪u, z.1⟫_𝕜 = ⟪f, z.2⟫_𝕜 := by
  let A := (LinearMap.fst 𝕜 H K).comp S.subtype
  let B := (LinearMap.snd 𝕜 H K).comp S.subtype
  have bound (z : S) : ‖B z‖ ≤ C * ‖A z‖ := cap z z.property
  have inj : Function.Injective A := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro z hz
    have hy := bound z
    rw [hz, norm_zero, mul_zero] at hy
    exact Subtype.ext (Prod.ext hz (norm_le_zero_iff.mp hy))
  let e := LinearEquiv.ofInjective A inj
  let l := (innerSL 𝕜 f).toLinearMap.comp (B.comp e.symm.toLinearMap)
  have hl (x : A.range) : ‖l x‖ ≤ C * ‖f‖ * ‖x‖ := by
    have h := bound (e.symm x)
    rw [show A (e.symm x) = (x : H) from LinearEquiv.ofInjective_symm_apply A x] at h
    refine (norm_inner_le_norm (𝕜 := 𝕜) f (B (e.symm x))).trans ?_
    rw [mul_comm C ‖f‖, mul_assoc]
    exact mul_le_mul_of_nonneg_left h (norm_nonneg _)
  obtain ⟨F,act,norm⟩ := exists_extension_norm_eq A.range (l.mkContinuous _ hl)
  refine ⟨(toDual 𝕜 H).symm F, ?_, ?_⟩
  · rw [LinearIsometryEquiv.norm_map, norm]
    exact l.mkContinuous_norm_le (mul_nonneg hc (norm_nonneg _)) hl
  · intro z hz
    rw [toDual_symm_apply]
    let w : S := ⟨z,hz⟩
    refine (act (e w)).trans ?_
    change ⟪f, B (e.symm (e w))⟫_𝕜 = _
    rw [e.symm_apply_apply]
    rfl

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem norm_sq_toL2 {v : Ω → ℂ} (h : MemLp v 2 μ) :
    ‖h.toLp v‖ ^ 2 = ∫ x, ‖v x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h.coeFn_toLp] with x hx
  rw [real_inner_self_eq_norm_sq, hx]

private theorem memLp_conj_l2 {v : Ω → ℂ} (h : MemLp v 2 μ) :
    MemLp (fun x => conj (v x)) 2 μ := by
  apply (memLp_two_iff_integrable_sq_norm
    (Complex.continuous_conj.comp_aestronglyMeasurable h.aestronglyMeasurable)).mpr
  simpa only [Function.comp_apply, Complex.norm_conj] using h.norm.integrable_sq

/-- In the distributional pairing there is no conjugate on the test.
Conjugate the datum before transposition and the representative afterwards.
The same constant works for every datum and for arbitrary measures. -/
theorem exists_l2_weak_solution {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {A B : ι → Ω → ℂ} (ha : ∀ i, MemLp (A i) 2 μ) (hb : ∀ i, MemLp (B i) 2 μ)
    (zero : ∃ i, A i = 0 ∧ B i = 0)
    (add : ∀ i j, ∃ k, A k = A i + A j ∧ B k = B i + B j)
    (smul : ∀ (c : ℂ) i, ∃ k, A k = c • A i ∧ B k = c • B i)
    {C : ℝ} (hc : 0 ≤ C)
    (bound : ∀ i, (∫ x, ‖B i x‖ ^ 2 ∂μ) ≤ C^2 * ∫ x, ‖A i x‖ ^ 2 ∂μ)
    {f : Ω → ℂ} (hf : MemLp f 2 μ) :
    ∃ u : Ω → ℂ, MemLp u 2 μ ∧
      (∫ x, ‖u x‖ ^ 2 ∂μ) ≤ C^2 * (∫ x, ‖f x‖ ^ 2 ∂μ) ∧
      ∀ i, (∫ x, u x * A i x ∂μ) = ∫ x, f x * B i x ∂μ := by
  let pair := fun i => ((ha i).toLp (A i), (hb i).toLp (B i))
  let S : Submodule ℂ (Lp ℂ 2 μ × Lp ℂ 2 μ) :=
    { carrier := Set.range pair
      zero_mem' := by
        obtain ⟨i,h,k⟩ := zero
        refine ⟨i, Prod.ext ?_ ?_⟩
        · exact ((ha i).toLp_congr MemLp.zero h.eventuallyEq).trans (MemLp.toLp_zero _)
        · exact ((hb i).toLp_congr MemLp.zero k.eventuallyEq).trans (MemLp.toLp_zero _)
      add_mem' := by
        rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
        obtain ⟨k,h,g⟩ := add i j
        refine ⟨k, Prod.ext ?_ ?_⟩
        · exact ((ha k).toLp_congr ((ha i).add (ha j)) h.eventuallyEq).trans
            ((ha i).toLp_add (ha j))
        · exact ((hb k).toLp_congr ((hb i).add (hb j)) g.eventuallyEq).trans
            ((hb i).toLp_add (hb j))
      smul_mem' := by
        rintro c _ ⟨i,rfl⟩
        obtain ⟨k,h,g⟩ := smul c i
        refine ⟨k, Prod.ext ?_ ?_⟩
        · exact ((ha k).toLp_congr ((ha i).const_smul c) h.eventuallyEq).trans
            (MemLp.toLp_const_smul c (ha i))
        · exact ((hb k).toLp_congr ((hb i).const_smul c) g.eventuallyEq).trans
            (MemLp.toLp_const_smul c (hb i)) }
  have cap : ∀ z ∈ S, ‖z.2‖ ≤ C * ‖z.1‖ := by
    rintro _ ⟨i,rfl⟩
    apply le_of_sq_le_sq _ (mul_nonneg hc (norm_nonneg _))
    rw [mul_pow]
    change ‖(hb i).toLp (B i)‖ ^ 2 ≤ C^2 * ‖(ha i).toLp (A i)‖ ^ 2
    rw [norm_sq_toL2, norm_sq_toL2]
    exact bound i
  let F := (memLp_conj_l2 hf).toLp _
  obtain ⟨v,hv,eq⟩ := exists_weak_adjoint_of_relation S hc cap F
  refine ⟨fun x => conj (v x), memLp_conj_l2 (Lp.memLp v), ?_, ?_⟩
  · have hh := pow_le_pow_left₀ (norm_nonneg _) hv 2
    rw [mul_pow, show ‖F‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ by
      simpa only [Complex.norm_conj] using norm_sq_toL2 (memLp_conj_l2 hf)] at hh
    simp only [Complex.norm_conj]
    rw [← norm_sq_toL2 (Lp.memLp v), Lp.toLp_coeFn]
    exact hh
  · intro i
    have e : ⟪v, (ha i).toLp (A i)⟫_ℂ = ⟪F, (hb i).toLp (B i)⟫_ℂ :=
      eq (pair i) (Set.mem_range_self _)
    rw [L2.inner_def, L2.inner_def] at e
    refine Eq.trans ?_ (e.trans ?_)
    · apply integral_congr_ae
      filter_upwards [(ha i).coeFn_toLp] with x hx
      rw [RCLike.inner_apply, hx, mul_comm]
    · apply integral_congr_ae
      filter_upwards [(hb i).coeFn_toLp, (memLp_conj_l2 hf).coeFn_toLp] with x hx hy
      change F x = conj (f x) at hy
      rw [RCLike.inner_apply, hx, hy, starRingEnd_self_apply, mul_comm]

/-- The graph condition is automatic for linear pairs on a test space. -/
theorem exists_l2_weak_solution_of_linear {Ω ι : Type*} [MeasurableSpace Ω]
    [AddCommGroup ι] [Module ℂ ι] (μ : Measure Ω) {A B : ι →ₗ[ℂ] (Ω → ℂ)}
    (ha : ∀ i, MemLp (A i) 2 μ) (hb : ∀ i, MemLp (B i) 2 μ)
    {C : ℝ} (hc : 0 ≤ C)
    (bound : ∀ i, (∫ x, ‖B i x‖ ^ 2 ∂μ) ≤ C^2 * ∫ x, ‖A i x‖ ^ 2 ∂μ)
    {f : Ω → ℂ} (hf : MemLp f 2 μ) :
    ∃ u : Ω → ℂ, MemLp u 2 μ ∧
      (∫ x, ‖u x‖ ^ 2 ∂μ) ≤ C^2 * (∫ x, ‖f x‖ ^ 2 ∂μ) ∧
      ∀ i, (∫ x, u x * A i x ∂μ) = ∫ x, f x * B i x ∂μ :=
  exists_l2_weak_solution μ ha hb ⟨0, map_zero A, map_zero B⟩
    (fun i j => ⟨i+j, map_add A i j, map_add B i j⟩)
    (fun c i => ⟨c • i, map_smul A c i, map_smul B c i⟩) hc bound hf

end Kahler
