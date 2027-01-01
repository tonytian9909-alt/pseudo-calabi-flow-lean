module

public import Kahler.Sobolev.SurfaceEstimate
public import Kahler.CoverApproximation
import Kahler.CoverKernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The W²,² norm on chartwise C² tests

The triangle inequality follows from a weighted parallelogram identity.
Only the squared Hessian norm needs to be integrable, so this argument
never introduces measurable sections of a bundle of normal frames.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open MeasureTheory ComplexCoordinates
open scoped Topology

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace M]
  {a : ComplexCover ι κ M} (b : a.Potential) {f g : M → ℝ}

theorem normalSecond_linear (hf : a.Twice f) (hg : a.Twice g) (r s : ℝ) (x : M) :
    b.normalSecond (fun y => r * f y + s * g y) x =
      r • b.normalSecond f x + s • b.normalSecond g x := by
  have smooth {v : M → ℝ} (h : a.Twice v) : ContDiffAt ℝ 2 (v ∘ b.param b x) 0 :=
    ((h (a.index x)).contDiffAt ((a.e _).open_source.mem_nhds
      (b.param_mem b x).self_of_nhds)).comp 0
        (((b.coordinates b x).coord.smooth_at.restrict_scalars ℝ).of_le (by norm_num))
  have add {u v : (ι → ℂ) → ℝ} (hu : ContDiffAt ℝ 2 u 0) (hv : ContDiffAt ℝ 2 v 0) :
      fderiv ℝ (fderiv ℝ (u + v)) 0 = fderiv ℝ (fderiv ℝ u) 0 + fderiv ℝ (fderiv ℝ v) 0 := by
    have e : fderiv ℝ (u + v) =ᶠ[𝓝 0] fderiv ℝ u + fderiv ℝ v := by
      filter_upwards [hu.eventually (by simp), hv.eventually (by simp)] with z p q
      exact fderiv_add (p.differentiableAt (by norm_num)) (q.differentiableAt (by norm_num))
    exact e.fderiv_eq.trans (fderiv_add
      ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
      ((hv.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero))
  change fderiv ℝ (fderiv ℝ (r • (f ∘ b.param b x) + s • (g ∘ b.param b x))) 0 = _
  rw [add (u := r • (f ∘ b.param b x)) (v := s • (g ∘ b.param b x))
    ((smooth hf).const_smul r) ((smooth hg).const_smul s)]
  simp only [fderiv_const_smul_field, Pi.smul_apply, normalSecond]

private theorem hessian_weighted (hf : a.Twice f) (hg : a.Twice g) (r s : ℝ) (x : M) :
    r * s * b.normalHessianSq (fun y => 1 * f y + 1 * g y) x +
      b.normalHessianSq (fun y => s * f y + -r * g y) x =
      (r+s) * (s * b.normalHessianSq f x + r * b.normalHessianSq g x) := by
  unfold normalHessianSq
  dsimp only
  have e (v : M → ℝ) : fderiv ℝ (fderiv ℝ (v ∘ b.param b x)) 0 = b.normalSecond v x := rfl
  simp only [e, b.normalSecond_linear hf hg, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  simp
  ring

variable [Fintype κ] [CompactSpace M] [Nonempty M] [MeasurableSpace M] [BorelSpace M]
  (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

private def densityW22 (v : M → ℝ) (x : M) :=
  v x ^ 2 - 2 * (v x * b.laplacian v x) + b.normalHessianSq v x

private theorem densityW22_integral (hf : a.Twice f) :
    Integrable (b.densityW22 f) (b.probability ν) ∧
    (∫ x, b.densityW22 f x ∂b.probability ν) = b.sobolevW22 ν f ^ 2 := by
  obtain ⟨A,ha,ric⟩ := b.ricci_size_bound
  have h := (b.integral_normalHessianSq_le a.cutoffs ν ha ric hf).1
  have c := a.continuous_test hf
  have i : Integrable (fun x => f x ^ 2) (b.probability ν) :=
    (c.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have j : Integrable (fun x => 2 * (f x * b.laplacian f x)) (b.probability ν) :=
    ((c.mul (b.continuous_laplacian hf)).const_mul 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  refine ⟨(i.sub j).add h,?_⟩
  rw [b.sobolevW22_sq, ← b.pairing_self a.cutoffs ν hf, pairing]
  unfold densityW22
  rw [integral_add (f := fun x => f x ^ 2 - 2 * (f x * b.laplacian f x)) (i.sub j) h,
    integral_sub i j, integral_const_mul]
  ring

/-- The weighted parallelogram identity with arbitrary real coefficients. -/
theorem sobolevW22_weighted (hf : a.Twice f) (hg : a.Twice g) (r s : ℝ) :
    r * s * b.sobolevW22 ν (f + g) ^ 2 + b.sobolevW22 ν (s • f - r • g) ^ 2 =
      (r+s) * (s * b.sobolevW22 ν f ^ 2 + r * b.sobolevW22 ν g ^ 2) := by
  let v := fun y => 1 * f y + 1 * g y
  let u := fun y => s * f y + -r * g y
  have hv : a.Twice v := hf.linear hg 1 1
  have hu : a.Twice u := hf.linear hg s (-r)
  have add : f + g = v := by ext x; simp [v]
  have sub : s • f - r • g = u := by ext x; simp [u,sub_eq_add_neg]
  obtain ⟨iv,ev⟩ := b.densityW22_integral ν hv
  obtain ⟨iu,eu⟩ := b.densityW22_integral ν hu
  obtain ⟨i₁,e₁⟩ := b.densityW22_integral ν hf
  obtain ⟨i₂,e₂⟩ := b.densityW22_integral ν hg
  rw [add, sub, ← ev, ← eu, ← e₁, ← e₂, ← integral_const_mul,
    ← integral_add (iv.const_mul (r * s)) iu,
    ← integral_const_mul, ← integral_const_mul, ← integral_add (i₁.const_mul s) (i₂.const_mul r),
    ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only [densityW22,v,u]
  rw [b.laplacian_linear hf hg, b.laplacian_linear hf hg]
  linarith only [b.hessian_weighted hf hg r s x]

omit [CompactSpace M] [Nonempty M] in
theorem sobolevW22_nonneg (v : M → ℝ) : 0 ≤ b.sobolevW22 ν v :=
  Real.sqrt_nonneg _

theorem sobolevW22_smul (hf : a.Twice f) (s : ℝ) :
    b.sobolevW22 ν (s • f) = ‖s‖ * b.sobolevW22 ν f := by
  have eq := b.sobolevW22_weighted ν hf hf 0 s
  simp only [zero_mul,zero_smul,sub_zero,zero_add,add_zero,← mul_assoc,← sq] at eq
  apply (sq_eq_sq₀ (b.sobolevW22_nonneg ν _) (mul_nonneg (norm_nonneg _)
    (b.sobolevW22_nonneg ν _))).mp
  rw [mul_pow,Real.norm_eq_abs,sq_abs,eq]

@[simp]
theorem sobolevW22_zero : b.sobolevW22 ν 0 = 0 := by
  have h : a.Twice 0 := fun _ => contDiffOn_const
  simpa only [zero_smul,norm_zero,zero_mul] using b.sobolevW22_smul ν h 0

theorem sobolevW22_eq_zero_iff (hf : a.Twice f) :
    b.sobolevW22 ν f = 0 ↔ f = 0 := by
  refine ⟨fun h => ?_,fun e => by rw [e,b.sobolevW22_zero]⟩
  have h₁ : 0 ≤ ∫ x, f x ^ 2 ∂b.probability ν := integral_nonneg fun _ => sq_nonneg _
  have h₂ : 0 ≤ ∫ x, b.normalHessianSq f x ∂b.probability ν :=
    integral_nonneg (b.normalHessianSq_nonneg f)
  have e := b.sobolevW22_sq ν f
  rw [h] at e
  exact funext ((b.integral_sq_zero ν (a.continuous_test hf)).mp
    (by linarith only [e,h₁,h₂,b.dirichlet_nonneg ν f]))

theorem sobolevW22_add_le (hf : a.Twice f) (hg : a.Twice g) :
    b.sobolevW22 ν (f + g) ≤ b.sobolevW22 ν f + b.sobolevW22 ν g := by
  by_cases h₁ : f = 0
  · simp [h₁]
  by_cases h₂ : g = 0
  · simp [h₂]
  have h : 0 < b.sobolevW22 ν f * b.sobolevW22 ν g := mul_pos
    ((b.sobolevW22_nonneg ν _).lt_of_ne (Ne.symm (mt (b.sobolevW22_eq_zero_iff ν hf).mp h₁)))
    ((b.sobolevW22_nonneg ν _).lt_of_ne (Ne.symm (mt (b.sobolevW22_eq_zero_iff ν hg).mp h₂)))
  apply le_of_sq_le_sq _ (add_nonneg (b.sobolevW22_nonneg ν _) (b.sobolevW22_nonneg ν _))
  apply le_of_mul_le_mul_left _ h
  have q := b.sobolevW22_weighted ν hf hg (b.sobolevW22 ν f) (b.sobolevW22 ν g)
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans (q.trans_le (by apply le_of_eq; ring))

/-- Use this bundled seminorm on the existing space of C² tests.
It has trivial kernel by `sobolevW22_eq_zero_iff`. No global instance
is chosen since both the potential and the measure are parameters. -/
def w22Seminorm : Seminorm ℝ a.Test where
  toFun v := b.sobolevW22 ν v.val
  map_zero' := b.sobolevW22_zero ν
  add_le' f g := b.sobolevW22_add_le ν f.property g.property
  smul' s f := b.sobolevW22_smul ν f.property s
  neg' f := by
    simpa using b.sobolevW22_smul ν (f := f.val) f.property (-1)


end Kahler.ComplexCover.Potential
