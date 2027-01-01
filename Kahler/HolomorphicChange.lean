module

public import Kahler.CofactorChange
import Mathlib.Tactic.Ring

/-! # Pullback of the complex Hessian

The coordinate map φ goes from the fixed coordinates (U,V) to (X,Y).
The matrix A has source directions as rows, so ∂(f ∘ φ) = A ∂f and
its mixed Hessian is A (∂∂̄f) Aᴴ. The Cauchy–Riemann equations are
imposed on the actual real derivative in a neighbourhood. Only the
matrix at the centre needs to be invertible for a metric change.
-/

@[expose] public section
noncomputable section
namespace Kahler
open Matrix ComplexHessian ScalarHessian Filter
open scoped ComplexConjugate Topology

variable {ι E D : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  {X Y : ι → E} {U V : ι → D} {φ : D → E} {z : D} {f u : E → ℂ}

/-- Coordinates on the target are real-linear and reconstruct vectors
in the given directions. The domain need only supply pairs of directions. -/
structure HolomorphicChange (X Y : ι → E) (U V : ι → D) (φ : D → E) (z : D) where
  coord : ι → E →L[ℝ] ℂ
  resolve : ∀ v, v = ∑ k, ((coord k v).re • X k + (coord k v).im • Y k)
  smooth : ContDiffAt ℝ 2 φ z
  cr : ∀ᶠ y in 𝓝 z, ∀ i k, coord k (fderiv ℝ φ y (V i)) =
    Complex.I * coord k (fderiv ℝ φ y (U i))

namespace HolomorphicChange
variable (h : HolomorphicChange X Y U V φ z)

def jac (y : D) : Matrix ι ι ℂ :=
  Matrix.of fun i k => h.coord k (fderiv ℝ φ y (U i))

private theorem first {y : D} (hd : DifferentiableAt ℝ φ y)
    (hc : ∀ i k, h.coord k (fderiv ℝ φ y (V i)) = Complex.I * h.coord k (fderiv ℝ φ y (U i)))
    (hf : DifferentiableAt ℝ f (φ y)) (i : ι) :
    dz (U i) (V i) (f ∘ φ) y = ∑ k, h.jac y i k * dz (X k) (Y k) f (φ y) ∧
    dbar (U i) (V i) (f ∘ φ) y = ∑ k, conj (h.jac y i k) * dbar (X k) (Y k) f (φ y) := by
  have he (v : D) : fderiv ℝ (f ∘ φ) y v =
      ∑ k, (((h.coord k (fderiv ℝ φ y v)).re : ℂ) * fderiv ℝ f (φ y) (X k) +
        ((h.coord k (fderiv ℝ φ y v)).im : ℂ) * fderiv ℝ f (φ y) (Y k)) := by
    rw [fderiv_comp y hf hd, ContinuousLinearMap.comp_apply]
    conv_lhs => rw [h.resolve (fderiv ℝ φ y v)]
    simp only [map_sum, map_add, map_smul, Complex.real_smul]
  simp only [dz, dbar, he, hc, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    Finset.sum_div, jac, Matrix.of_apply]
  constructor <;> refine Finset.sum_congr rfl fun k _ => ?_ <;>
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

theorem gradient (hf : DifferentiableAt ℝ f (φ z)) :
    grad U V (f ∘ φ) z = h.jac z *ᵥ grad X Y f (φ z) :=
  funext fun i => (h.first (h.smooth.differentiableAt (by norm_num)) h.cr.self_of_nhds hf i).1

theorem antiholomorphic (hf : DifferentiableAt ℝ f (φ z)) :
    (fun j => dbar (U j) (V j) (f ∘ φ) z) =
      (h.jac z).map conj *ᵥ fun j => dbar (X j) (Y j) f (φ z) :=
  funext fun i => (h.first (h.smooth.differentiableAt (by norm_num)) h.cr.self_of_nhds hf i).2

/-- The conjugate Jacobian contributes no derivative to the mixed
Hessian. This is where the neighbourhood form of CR is needed. -/
theorem conjugate_jac (i j k : ι) :
    DifferentiableAt ℝ (fun y => conj (h.jac y j k)) z ∧
    dz (U i) (V i) (fun y => conj (h.jac y j k)) z = 0 := by
  let g := h.coord k ∘ φ
  have hg : ContDiffAt ℝ 2 g z := (h.coord k).contDiff.contDiffAt.comp z h.smooth
  have cr : ∀ᶠ y in 𝓝 z, dz (U j) (V j) g y = h.jac y j k ∧ dbar (U i) (V i) g y = 0 := by
    filter_upwards [h.cr, h.smooth.eventually (by simp)] with y hc hy
    have he := ((h.coord k).hasFDerivAt.comp y (hy.differentiableAt (by norm_num)).hasFDerivAt).fderiv
    simp only [g, dz, dbar, he, ContinuousLinearMap.comp_apply, hc, ← mul_assoc,
      Complex.I_mul_I, jac, Matrix.of_apply]
    constructor <;> ring
  have he : (fun y => h.jac y j k) =ᶠ[𝓝 z] dz (U j) (V j) g :=
    cr.mono fun _ hy => hy.1.symm
  have hd := ((contDiff_dz (U j) (V j) hg (m := 1) (by norm_num)).differentiableAt
    one_ne_zero).congr_of_eventuallyEq he
  refine ⟨Complex.conjCLE.differentiableAt.comp _ hd, ?_⟩
  have hz : dbar (U i) (V i) g =ᶠ[𝓝 z] (fun _ => 0) := cr.mono fun _ hy => hy.2
  rw [← conj_dbar _ _ hd, dbar_congr _ _ he, ← dz_dbar _ _ _ _ hg, dz_congr _ _ hz]
  simp [dz]

private theorem dz_sum (X Y : D) {a b : ι → D → ℂ}
    (ha : ∀ k, DifferentiableAt ℝ (a k) z ∧ dz X Y (a k) z = 0)
    (hb : ∀ k, DifferentiableAt ℝ (b k) z) :
    dz X Y (fun y => ∑ k, a k y * b k y) z = ∑ k, a k z * dz X Y (b k) z := by
  have e (k : ι) : dz X Y (fun y => a k y * b k y) z = a k z * dz X Y (b k) z := by
    have hh := (ha k).2
    rw [dz_eq] at hh ⊢
    rw [dir_mul _ _ _ (ha k).1 (hb k), hh, mul_zero, add_zero]
  simp_rw [← e]
  simp only [dz, fderiv_fun_sum (fun k _ => (ha k).1.fun_mul (hb k)), _root_.sum_apply,
    Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]

theorem hessian (hf : ContDiffAt ℝ 2 f (φ z)) :
    gram U V (f ∘ φ) z = h.jac z * gram X Y f (φ z) * (h.jac z)ᴴ := by
  ext i j : 1
  let a := fun k y => conj (h.jac y j k)
  let b := fun k => dbar (X k) (Y k) f ∘ φ
  have hb (k : ι) : DifferentiableAt ℝ (dbar (X k) (Y k) f) (φ z) :=
    (contDiff_dbar _ _ hf (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have he : dbar (U j) (V j) (f ∘ φ) =ᶠ[𝓝 z] fun y => ∑ k, a k y * b k y := by
    filter_upwards [h.cr, h.smooth.eventually (by simp),
      h.smooth.continuousAt.eventually (hf.eventually (by simp))] with y hc hy hfy
    exact (h.first (hy.differentiableAt (by norm_num)) hc (hfy.differentiableAt (by norm_num)) j).2
  change dz (U i) (V i) (dbar (U j) (V j) (f ∘ φ)) z = _
  rw [dz_congr _ _ he, dz_sum _ _ (a := a) (b := b) (h.conjugate_jac i j)
    (fun k => (hb k).comp z (h.smooth.differentiableAt (by norm_num))), Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm, conjTranspose_apply, Complex.star_def]
  exact congrArg (· * a k z) (congrFun (h.gradient (hb k)) i)

/-- Local scalar representatives need agree only near the chart centre. -/
theorem hessian_of_germ {g : D → ℂ} (hf : ContDiffAt ℝ 2 f (φ z))
    (he : g =ᶠ[𝓝 z] f ∘ φ) :
    gram U V g z = h.jac z * gram X Y f (φ z) * (h.jac z)ᴴ := by
  rw [← h.hessian hf]
  exact gram_congr _ _ he

theorem testChange {g v : D → ℂ} (hf : ContDiffAt ℝ 2 f (φ z))
    (hu : DifferentiableAt ℝ u (φ z)) (hg : g =ᶠ[𝓝 z] f ∘ φ) (hv : v =ᶠ[𝓝 z] u ∘ φ) :
    RealFlux.TestChange (h.jac z) X Y f u (φ z) U V g v z := by
  refine ⟨h.hessian_of_germ hf hg, ?_, ?_⟩
  · rw [← h.gradient hu]
    exact funext fun _ => dz_congr _ _ hv
  · rw [← h.antiholomorphic (hf.differentiableAt (by norm_num))]
    exact funext fun _ => dbar_congr _ _ hg

def metricChange [DecidableEq ι] {g v : D → ℂ} (unit : IsUnit (h.jac z).det)
    (hf : ContDiffAt ℝ 2 f (φ z)) (hu : ContDiffAt ℝ 2 u (φ z))
    (hg : g =ᶠ[𝓝 z] f ∘ φ) (hv : v =ᶠ[𝓝 z] u ∘ φ) :
    RealFlux.MetricChange (gram X Y f (φ z)) (gram X Y u (φ z)) (gram U V g z) (gram U V v z) :=
  ⟨h.jac z, unit, h.hessian_of_germ hf hg, h.hessian_of_germ hu hv⟩

/-- The chart potentials may differ by pluriharmonic summands.
Only the mixed Hessian of their difference at the point is needed. -/
theorem hessian_of_pluriharmonic {g : D → ℂ} (hf : ContDiffAt ℝ 2 f (φ z))
    (hg : ContDiffAt ℝ 2 g z) (zero : gram U V (g - f ∘ φ) z = 0) :
    gram U V g z = h.jac z * gram X Y f (φ z) * (h.jac z)ᴴ := by
  rw [← h.hessian hf]
  ext i j : 1
  have e := metric_linear U V 1 (-1) hg (hf.comp z h.smooth) i j
  simp only [one_mul, neg_one_mul, ← sub_eq_add_neg] at e
  apply sub_eq_zero.mp
  exact e.symm.trans (congrFun (congrFun zero i) j)

def metricChange_of_pluriharmonic [DecidableEq ι] {g v : D → ℂ} (unit : IsUnit (h.jac z).det)
    (hf : ContDiffAt ℝ 2 f (φ z)) (hu : ContDiffAt ℝ 2 u (φ z))
    (hg : ContDiffAt ℝ 2 g z) (hv : ContDiffAt ℝ 2 v z)
    (zf : gram U V (g - f ∘ φ) z = 0) (zu : gram U V (v - u ∘ φ) z = 0) :
    RealFlux.MetricChange (gram X Y f (φ z)) (gram X Y u (φ z)) (gram U V g z) (gram U V v z) :=
  ⟨h.jac z, unit, h.hessian_of_pluriharmonic hf hg zf, h.hessian_of_pluriharmonic hu hv zu⟩

/-- When the two potential differences represent the same scalar,
checking the background gauge suffices for both metrics. -/
def metricChange_of_difference [DecidableEq ι] {g v : D → ℂ} (unit : IsUnit (h.jac z).det)
    (hf : ContDiffAt ℝ 2 f (φ z)) (hu : ContDiffAt ℝ 2 u (φ z))
    (hg : ContDiffAt ℝ 2 g z) (hv : ContDiffAt ℝ 2 v z)
    (same : g - v =ᶠ[𝓝 z] (f - u) ∘ φ) (zero : gram U V (v - u ∘ φ) z = 0) :
    RealFlux.MetricChange (gram X Y f (φ z)) (gram X Y u (φ z)) (gram U V g z) (gram U V v z) :=
  h.metricChange_of_pluriharmonic unit hf hu hg hv (by
    have he : g - f ∘ φ =ᶠ[𝓝 z] v - u ∘ φ := by
      filter_upwards [same] with y hy
      simp only [Pi.sub_apply, Function.comp_apply] at hy ⊢
      rw [show g y = (f (φ y) - u (φ y)) + v y from sub_eq_iff_eq_add.mp hy]
      ring
    rw [← zero]
    exact gram_congr _ _ he) zero

/-- Standard target coordinates. The Cauchy–Riemann equations can be
given as vector identities, with no coordinate decomposition as input. -/
def standard [DecidableEq ι] (U V : ι → D) {ψ : D → ι → ℂ}
    (hs : ContDiffAt ℝ 2 ψ z)
    (hc : ∀ᶠ y in 𝓝 z, ∀ i, fderiv ℝ ψ y (V i) = Complex.I • fderiv ℝ ψ y (U i)) :
    HolomorphicChange (fun k => Pi.single k 1) (fun k => Pi.single k Complex.I) U V ψ z where
  coord := fun k => ContinuousLinearMap.proj k
  resolve v := by
    funext i
    rw [Finset.sum_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp [Complex.real_smul, Complex.re_add_im]
    · intro k _ hk
      simp [Pi.single_eq_of_ne hk.symm]
  smooth := hs
  cr := hc.mono fun y hy i k => congrFun (hy i) k

end HolomorphicChange
end Kahler
