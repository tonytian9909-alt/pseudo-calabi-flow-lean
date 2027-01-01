module

public import Kahler.LinearizedGreen
public import PCF.Linearization.Cover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The linearized energy calculation in §5.5

The input F is the log density, S the auxiliary pressure in (5.25).
Only an upper bound on −ΔS is used. Q is the nonlocal operator from
the linearization, unrelated to S.
-/
@[expose] public section
noncomputable section
namespace PCF.ParabolicTheory
open Kahler ComplexCover MeasureTheory Set
open scoped RealInnerProductSpace

private theorem variation_point {δ B F S G : ℝ} (v L : ℝ) (hf : |F| ≤ δ) (hs : -S ≤ B)
    (hg : 0 ≤ G) :
    F * (2*v*L + 2*G) - v^2*S ≤
      2*δ*G + (1/2+B)*v^2 + 2*δ^2*L^2 := by
  have l := mul_le_mul_of_nonneg_right (sq_le_sq.mpr
    (hf.trans (le_abs_self δ))) (sq_nonneg L)
  linarith only [sq_nonneg (v - 2*F*L), l,
    mul_le_mul_of_nonneg_right (le_trans (le_abs_self F) hf) hg,
    mul_le_mul_of_nonneg_right hs (sq_nonneg v)]

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [TopologicalSpace M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] {a : ComplexCover ι κ M}
  (u : a.Potential) (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
  {v F S : M → ℝ} {δ B : ℝ}

private theorem integ {μ : Measure M} [IsFiniteMeasure μ] {f : M → ℝ} (h : Continuous f) :
    Integrable f μ := h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

include w
/-- Twice (5.26). This only uses one spatial slice. No time derivative
of a metric coefficient occurs in the constant. -/
theorem volume_variation_le
    (hv : ∀ i, ContDiffOn ℝ 2 (v ∘ a.e i) (a.e i).source)
    (hf : ∀ i, ContDiffOn ℝ 2 (F ∘ a.e i) (a.e i).source)
    (hs : ∀ i, ContDiffOn ℝ 2 (S ∘ a.e i) (a.e i).source)
    (hf' : ∀ x, |F x| ≤ δ) (hs' : ∀ x, -u.laplacian S x ≤ B) :
    (∫ x, v x^2 * (u.laplacian F x - u.laplacian S x) ∂u.volume ν) ≤
      2*δ * (∫ x, u.gradEnergy v x ∂u.volume ν) +
      (1/2+B) * (∫ x, v x^2 ∂u.volume ν) +
      2*δ^2 * (∫ x, u.laplacian v x^2 ∂u.volume ν) := by
  let := u.volume_finite ν
  have h2 (i) : ContDiffOn ℝ 2 ((fun x => v x^2) ∘ a.e i) (a.e i).source := (hv i).pow 2
  have cv : Continuous (fun x => v x^2) := a.continuous_test h2
  have i (H) (h : Continuous (H : M → ℝ)) :
      Integrable (fun x => v x^2 * H x) (u.volume ν) := integ (cv.mul h)
  have g := (integ (μ := u.volume ν) (u.continuous_gradEnergy hv)).const_mul (2*δ)
  have t := (integ (μ := u.volume ν) cv).const_mul (1/2+B)
  have l := (integ (μ := u.volume ν) (f := fun x => u.laplacian v x ^ 2)
    ((u.continuous_laplacian hv).pow 2)).const_mul (2*δ^2)
  have j : Integrable (fun x => F x * u.laplacian (fun y => v y^2) x) (u.volume ν) :=
    integ ((a.continuous_test hf).mul (u.continuous_laplacian h2))
  have gt : Integrable (fun x => 2*δ*u.gradEnergy v x + (1/2+B)*v x^2) (u.volume ν) :=
    g.add t
  simp_rw [mul_sub]
  rw [integral_sub (i _ (u.continuous_laplacian hf)) (i _ (u.continuous_laplacian hs)),
    u.integral_laplacian_symm hf h2 w ν,
    ← integral_sub j
      (i _ (u.continuous_laplacian hs)),
    ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add g t, ← integral_add gt l]
  apply integral_mono
    (j.sub
      (i _ (u.continuous_laplacian hs))) (gt.add l)
  intro x
  rw [Pi.sub_apply, Pi.add_apply, u.laplacian_sq hv x]
  exact variation_point _ _ (hf' x) (hs' x) (u.gradEnergy_nonneg v x)

omit w
/-- Pair a classical test function against an L² solution operator.
This applies directly to the Q produced by weak_pressure. -/
theorem pressure_work {M : Type*} [TopologicalSpace M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] (μ : Measure M) [IsFiniteMeasure μ]
    (Q : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) {q : ℝ} (hq : ‖Q‖ ≤ q) (v : C(M,ℝ)) :
    (∫ x, Q (ContinuousMap.toLp 2 μ ℝ v) x * v x ∂μ) ≤ q * ∫ x, v x^2 ∂μ := by
  let y := ContinuousMap.toLp 2 μ ℝ v
  rw [← test_pair, ← test_sq, sq, real_inner_comm, ← mul_assoc]
  exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
    ((Q.le_opNorm y).trans (mul_le_mul_of_nonneg_right hq (norm_nonneg _))) (norm_nonneg _))

include w
/-- Spatial part of the differential inequality for the squared L² norm.
The bound q on the pressure work can be taken as √K C by weak_pressure
and pressure_work. -/
theorem energy_rate {Q f : M → ℝ} {q : ℝ}
    (hv : ∀ i, ContDiffOn ℝ 2 (v ∘ a.e i) (a.e i).source)
    (hf : ∀ i, ContDiffOn ℝ 2 (F ∘ a.e i) (a.e i).source)
    (hs : ∀ i, ContDiffOn ℝ 2 (S ∘ a.e i) (a.e i).source)
    (hf' : ∀ x, |F x| ≤ δ) (hs' : ∀ x, -u.laplacian S x ≤ B)
    (cq : Continuous Q) (cf : Continuous f)
    (hq : (∫ x, Q x * v x ∂u.volume ν) ≤ q * ∫ x, v x^2 ∂u.volume ν) :
    (∫ x, 2 * (v x * (u.laplacian v x + Q x + f x)) +
        v x^2 * (u.laplacian F x - u.laplacian S x) ∂u.volume ν) +
      (2-2*δ) * (∫ x, u.gradEnergy v x ∂u.volume ν) ≤
      (3/2+B+2*q) * (∫ x, v x^2 ∂u.volume ν) +
      (∫ x, f x^2 ∂u.volume ν) + 2*δ^2 * (∫ x, u.laplacian v x^2 ∂u.volume ν) := by
  let := u.volume_finite ν
  let μ := u.volume ν
  have cv := a.continuous_test hv
  have i (H) (h : Continuous (H : M → ℝ)) : Integrable (fun x => v x * H x) μ :=
    integ (cv.mul h)
  have e : (∫ x, 2 * (v x * f x) ∂μ) ≤ (∫ x, v x^2 ∂μ) + ∫ x, f x^2 ∂μ := by
    have j : Integrable (fun x => v x^2) μ := integ (cv.pow 2)
    have k : Integrable (fun x => f x^2) μ := integ (cf.pow 2)
    rw [← integral_add j k]
    refine integral_mono ((i f cf).const_mul _) (j.add k) fun x => ?_
    linarith only [sq_nonneg (v x - f x)]
  rw [integral_const_mul] at e
  have cl := u.continuous_laplacian hv
  have k : Integrable (fun x => v x^2 * (u.laplacian F x - u.laplacian S x)) μ :=
    integ ((cv.pow 2).mul ((u.continuous_laplacian hf).sub (u.continuous_laplacian hs)))
  have j : Integrable (fun x => v x * (u.laplacian v x + Q x + f x)) μ :=
    i _ ((cl.add cq).add cf)
  have l : Integrable (fun x => v x * u.laplacian v x + v x * Q x) μ :=
    (i _ cl).add (i _ cq)
  rw [integral_add (j.const_mul _) k, integral_const_mul]
  simp_rw [mul_add (v _)]
  rw [integral_add l (i _ cf), integral_add (i _ cl) (i _ cq),
    u.integral_gradEnergy hv w ν]
  simp_rw [mul_comm (Q _) (v _)] at hq
  linarith only [e, hq, volume_variation_le u w ν hv hf hs hf' hs']

omit w
/-- Differentiate the moving L² energy after pulling it back to the fixed
reference volume. D is the velocity of v and A the log-volume velocity. -/
theorem energy_deriv (b : a.Potential) (g : ℝ → a.Potential)
    {I : Set ℝ} {t : ℝ} {z D A : ℝ → M → ℝ}
    (ht : t ∈ interior I)
    (hz : ContinuousOn (Function.uncurry z) (I ×ˢ univ))
    (hr : ContinuousOn (Function.uncurry fun s => b.ratio (g s)) (I ×ˢ univ))
    (hd : ContinuousOn (Function.uncurry D) (interior I ×ˢ univ))
    (ha : ContinuousOn (Function.uncurry A) (interior I ×ˢ univ))
    (dz : ∀ s ∈ interior I, ∀ x, HasDerivAt (fun j => z j x) (D s x) s)
    (dr : ∀ s ∈ interior I, ∀ x, HasDerivAt (fun j => b.ratio (g j) x) (A s x) s) :
    HasDerivAt (fun s => ∫ x, z s x^2 ∂(g s).volume ν)
      (∫ x, 2 * (z t x * D t x) + z t x^2 * A t x ∂(g t).volume ν) t := by
  let := b.volume_finite ν
  let y (s : ℝ) (x : M) := Real.exp (b.ratio (g s) x) * z s x^2
  let dy (s : ℝ) (x : M) := Real.exp (b.ratio (g s) x) *
    (2 * (z s x * D s x) + z s x^2 * A s x)
  have hy : ContinuousOn (Function.uncurry y) (I ×ˢ univ) := hr.rexp.mul (hz.pow 2)
  have hz' := hz.mono (prod_mono interior_subset (Subset.rfl : (univ : Set M) ⊆ univ))
  have hdy : ContinuousOn (Function.uncurry dy) (interior I ×ˢ univ) :=
    (hr.rexp.mono (prod_mono interior_subset Subset.rfl)).mul
      ((continuousOn_const.mul (hz'.mul hd)).add ((hz'.pow 2).mul ha))
  have d (s : ℝ) (h : s ∈ interior I) (x : M) :
      HasDerivAt (fun j => y j x) (dy s x) s := by
    unfold y dy
    convert (dr s h x).exp.mul ((dz s h x).pow 2) using 1
    norm_num
    ring
  have e : (fun s => ∫ x, z s x^2 ∂(g s).volume ν) = fun s => ∫ x, y s x ∂b.volume ν := by
    ext s
    rw [b.volume_ratio ν (g s), integral_exp_density (b.continuous_ratio _)]
  rw [e, b.volume_ratio ν (g t), integral_exp_density (b.continuous_ratio _)]
  exact TimeIntegral.integral_deriv hy hdy d ht

end PCF.ParabolicTheory
