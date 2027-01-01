module

public import Kahler.CofactorDivergence
public import Kahler.GreenCharts
import Mathlib.Tactic.Ring

/-! # Real fluxes for scalar complex Hessians

In the chart use ∂ᵢ = (Xᵢ − i Yᵢ) / 2. The real part of ∂ᵢB uses
the real component of B in direction Xᵢ and its imaginary component in
direction Yᵢ, each with a factor 1/2. The same two coefficients give
the real contraction against a scalar test.

C is a matrix density, for instance the usual or mixed cofactor,
in a fixed coordinate system. No diagonalization on the chart is used.
-/
@[expose] public section
noncomputable section
namespace Kahler
open ComplexHessian MatrixCalculus
open scoped Matrix.Norms.Operator

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {u a : E → ℝ} {f : E → ℂ} {C : E → Matrix ι ι ℂ}

namespace RealFlux

/-- Index order is (antiholomorphic, holomorphic, real axis).
The Boolean true selects X and false selects Y. -/
abbrev Index (ι : Type*) := ι × ι × Bool

def dirs (X Y : ι → E) (k : Index ι) : E :=
  if k.2.2 then X k.2.1 else Y k.2.1

def components (B : ι → ι → E → ℂ) (k : Index ι) (y : E) : ℝ :=
  if k.2.2 then (B k.1 k.2.1 y).re / 2 else (B k.1 k.2.1 y).im / 2

variable {B : ι → ι → E → ℂ}

theorem components_smooth_at (hB : ∀ j i, ContDiffAt ℝ 1 (B j i) x) (k : Index ι) :
    ContDiffAt ℝ 1 (components B k) x := by
  obtain ⟨j, i, b⟩ := k
  cases b
  · exact (Complex.imCLM.contDiff.contDiffAt.comp x (hB j i)).div_const 2
  · exact (Complex.reCLM.contDiff.contDiffAt.comp x (hB j i)).div_const 2

theorem components_smooth (hB : ∀ j i, ContDiff ℝ 1 (B j i)) (k : Index ι) :
    ContDiff ℝ 1 (components B k) :=
  contDiff_iff_contDiffAt.mpr fun _ =>
    components_smooth_at (fun j i => (hB j i).contDiffAt) k

theorem real_dz (X Y : E) (hf : DifferentiableAt ℝ f x) :
    (dz X Y f x).re =
      fderiv ℝ (fun y => (f y).re / 2) x X + fderiv ℝ (fun y => (f y).im / 2) x Y := by
  have h (L : ℂ →L[ℝ] ℝ) (v : E) :
      fderiv ℝ (fun y => L (f y) / 2) x v = L (fderiv ℝ f x v) / 2 := by
    simp only [div_eq_mul_inv]
    rw [mul_comm (L _)]
    exact DFunLike.congr_fun
      ((L.hasFDerivAt.comp x hf.hasFDerivAt).mul_const ((2:ℝ)⁻¹)).fderiv v
  rw [show fderiv ℝ (fun y => (f y).re / 2) x X = _ from h Complex.reCLM X,
    show fderiv ℝ (fun y => (f y).im / 2) x Y = _ from h Complex.imCLM Y]
  simp [dz]
  ring

theorem real_pair (X Y : E) (hu : DifferentiableAt ℝ u x) (b : ℂ) :
    (dz X Y (fun y => (u y : ℂ)) x * b).re =
      fderiv ℝ u x X * (b.re / 2) + fderiv ℝ u x Y * (b.im / 2) := by
  have h (v : E) : fderiv ℝ (fun y => (u y : ℂ)) x v = (fderiv ℝ u x v : ℂ) :=
    DFunLike.congr_fun (Complex.ofRealCLM.hasFDerivAt.comp x hu.hasFDerivAt).fderiv v
  simp [dz, h, Complex.mul_re]
  ring

variable (X Y : ι → E) [Fintype ι]

theorem divergence (hB : ∀ j i, DifferentiableAt ℝ (B j i) x) :
    (∑ k, fderiv ℝ (components B k) x (dirs X Y k)) =
      (∑ j, ∑ i, dz (X i) (Y i) (B j i) x).re := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  exact (real_dz (X i) (Y i) (hB j i)).symm

theorem along (hu : DifferentiableAt ℝ u x) (B : ι → ι → E → ℂ) :
    (∑ k, fderiv ℝ u x (dirs X Y k) * components B k x) =
      (∑ j, ∑ i, dz (X i) (Y i) (fun y => (u y : ℂ)) x * B j i x).re := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  exact (real_pair (X i) (Y i) hu (B j i x)).symm

/-- The local coefficients include the density in C. -/
def coeff (C : E → Matrix ι ι ℂ) (f : E → ℂ) (j i : ι) (y : E) : ℂ :=
  C y j i * dbar (X j) (Y j) f y

def pair (C : E → Matrix ι ι ℂ) (f : E → ℂ) (u : E → ℝ) (x : E) : ℝ :=
  (∑ j, ∑ i, dz (X i) (Y i) (fun y => (u y : ℂ)) x * coeff X Y C f j i x).re

theorem coeff_smooth_at (hc : ContDiffAt ℝ 1 C x) (hf : ContDiffAt ℝ 2 f x) (j i : ι) :
    ContDiffAt ℝ 1 (coeff X Y C f j i) x :=
  (contDiffAt_entries.mp hc j i).mul (contDiff_dbar _ _ hf (by norm_num))

theorem divergence_hessian_at (hc : ContDiffAt ℝ 1 C x) (hf : ContDiffAt ℝ 2 f x)
    (hz : ∀ j, (∑ i, dz (X i) (Y i) (fun y => C y j i) x) = 0) :
    (∑ k, fderiv ℝ (components (coeff X Y C f) k) x (dirs X Y k)) =
      (C x * gram X Y f x).trace.re := by
  rw [divergence X Y (fun j i => (coeff_smooth_at X Y hc hf j i).differentiableAt one_ne_zero)]
  exact congrArg Complex.re (ComplexHessian.divergence_hessian X Y
    (hc.differentiableAt one_ne_zero) hz hf)

/-- Multiply by any real weight. The extra term is the same contraction
as for derivatives of scalar tests. No sign restriction on a is needed. -/
theorem divergence_weighted_at (hc : ContDiffAt ℝ 1 C x) (hf : ContDiffAt ℝ 2 f x)
    (hz : ∀ j, (∑ i, dz (X i) (Y i) (fun y => C y j i) x) = 0)
    (ha : DifferentiableAt ℝ a x) :
    (∑ k, fderiv ℝ (a * components (coeff X Y C f) k) x (dirs X Y k)) =
      a x * (C x * gram X Y f x).trace.re + pair X Y C f a x := by
  let V := components (coeff X Y C f)
  have h (k : Index ι) :
      fderiv ℝ (a * V k) x (dirs X Y k) = a x * fderiv ℝ (V k) x (dirs X Y k) +
        fderiv ℝ a x (dirs X Y k) * V k x := by
    rw [fderiv_mul ha ((components_smooth_at (coeff_smooth_at X Y hc hf) k).differentiableAt
      one_ne_zero), mul_comm _ (V k x)]
    rfl
  change (∑ k, fderiv ℝ (a * V k) x (dirs X Y k)) = _
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [divergence_hessian_at X Y hc hf hz, along X Y ha]
  rfl

theorem coeff_smooth (hc : ContDiff ℝ 1 C) (hf : ContDiff ℝ 2 f) (j i : ι) :
    ContDiff ℝ 1 (coeff X Y C f j i) :=
  contDiff_iff_contDiffAt.mpr fun _ => coeff_smooth_at X Y hc.contDiffAt hf.contDiffAt j i

theorem divergence_hessian (hc : ContDiff ℝ 1 C) (hf : ContDiff ℝ 2 f)
    (hz : ∀ j, (∑ i, dz (X i) (Y i) (fun y => C y j i) x) = 0) :
    (∑ k, fderiv ℝ (components (coeff X Y C f) k) x (dirs X Y k)) =
      (C x * gram X Y f x).trace.re :=
  divergence_hessian_at X Y hc.contDiffAt hf.contDiffAt hz

theorem divergence_weighted (hc : ContDiff ℝ 1 C) (hf : ContDiff ℝ 2 f)
    (hz : ∀ j, (∑ i, dz (X i) (Y i) (fun y => C y j i) x) = 0)
    (ha : DifferentiableAt ℝ a x) :
    (∑ k, fderiv ℝ (a * components (coeff X Y C f) k) x (dirs X Y k)) =
      a x * (C x * gram X Y f x).trace.re + pair X Y C f a x :=
  divergence_weighted_at X Y hc.contDiffAt hf.contDiffAt hz ha

theorem along_weighted (hu : DifferentiableAt ℝ u x) (C : E → Matrix ι ι ℂ)
    (f : E → ℂ) (a : E → ℝ) :
    (∑ k, fderiv ℝ u x (dirs X Y k) * (a * components (coeff X Y C f) k) x) =
      a x * pair X Y C f u x := by
  change _ = a x * (∑ j, ∑ i, dz (X i) (Y i) (fun y => (u y : ℂ)) x *
    coeff X Y C f j i x).re
  rw [← along X Y hu, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _

end RealFlux

namespace MatrixCalculus
variable [Fintype ι] [DecidableEq ι] {g h : E → Matrix ι ι ℂ} {n : WithTop ℕ∞}

theorem contDiffAt_cofactor (hg : ContDiffAt ℝ n g x) (hu : IsUnit (g x).det) :
    ContDiffAt ℝ n (cofactor g) x :=
  (contDiffAt_det hg).fun_smul (contDiff_inv hg hu)

theorem contDiffAt_mixedCofactor (hg : ContDiffAt ℝ n g x) (hh : ContDiffAt ℝ n h x)
    (hu : IsUnit (g x).det) : ContDiffAt ℝ n (mixedCofactor g h) x := by
  rw [mixedCofactor_eq]
  have hw := (contDiff_inv hg hu).mul hh
  have hc := contDiffAt_cofactor hg hu
  have ht := (Matrix.traceLinearMap ι ℝ ℂ).toContinuousLinearMap.contDiff.contDiffAt.comp x hw
  exact (ht.fun_smul hc).sub (hw.mul hc)

end MatrixCalculus

namespace RealFlux

variable (X Y : ι → E) [Fintype ι]

/-- The regularity and cancellation needed from the coefficient density
throughout the coordinate domain. -/
structure Density (C : E → Matrix ι ι ℂ) : Prop where
  smooth : ContDiff ℝ 1 C
  zero : ∀ x j, (∑ i, dz (X i) (Y i) (fun y => C y j i) x) = 0

variable [DecidableEq ι] {p q : E → ℂ}

theorem Density.of_cofactor (hp : ContDiff ℝ 3 p)
    (hg : ∀ y, IsUnit (gram X Y p y).det) :
    Density X Y (cofactor (gram X Y p)) :=
  ⟨contDiff_iff_contDiffAt.mpr fun y =>
    contDiffAt_cofactor (contDiff_gram X Y hp.contDiffAt (by norm_num)) (hg y),
    fun y => dz_cofactor X Y hp.contDiffAt (hg y)⟩

theorem Density.of_mixedCofactor (hp : ContDiff ℝ 3 p) (hq : ContDiff ℝ 3 q)
    (hg : ∀ y, IsUnit (gram X Y p y).det) :
    Density X Y (mixedCofactor (gram X Y p) (gram X Y q)) :=
  ⟨contDiff_iff_contDiffAt.mpr fun y =>
    contDiffAt_mixedCofactor (contDiff_gram X Y hp.contDiffAt (by norm_num))
      (contDiff_gram X Y hq.contDiffAt (by norm_num)) (hg y),
    fun y => dz_mixedCofactor X Y hp.contDiffAt hq.contDiffAt (hg y)⟩

end RealFlux
open MeasureTheory

/-- Build a real chart for a weighted complex Hessian flux. The three
scalar identities identify the global Laplacian, pairing, and cutoff
error in this chart. They only involve derivatives of scalar inputs,
never of the coefficient density C or the flux. -/
def FluxChart.of_hessian {M : Type*} [MeasurableSpace M] [TopologicalSpace M]
    [MeasurableSpace E] [Fintype ι] {μ : Measure M} {ν : Measure E}
    {u lap pair χ err : M → ℝ} {X Y : ι → E}
    (region : Set M) (param : E → M) (cont : Continuous param)
    (ρ : E → ℝ) (meas : Measurable ρ) (nonneg : ∀ y, 0 ≤ ρ y)
    (volume : μ.restrict region = (ν.withDensity fun y => ENNReal.ofReal (ρ y)).map param)
    (outside : ∀ x ∉ region, χ x = 0 ∧ err x = 0)
    (cutoff : ContDiff ℝ 1 (χ ∘ param)) (compact : HasCompactSupport (χ ∘ param))
    (observable : ContDiff ℝ 1 (u ∘ param))
    (hC : RealFlux.Density X Y C) (hf : ContDiff ℝ 2 f) (ha : ContDiff ℝ 1 a)
    (hl : ∀ y, a y * (C y * gram X Y f y).trace.re + RealFlux.pair X Y C f a y =
      ρ y * lap (param y))
    (hp : ∀ y, a y * RealFlux.pair X Y C f (u ∘ param) y = ρ y * pair (param y))
    (he : ∀ y, a y * RealFlux.pair X Y C f (χ ∘ param) y = ρ y * err (param y)) :
    FluxChart μ ν u lap pair χ err (RealFlux.dirs X Y) where
  region := region
  param := param
  cont := cont
  ρ := ρ
  meas := meas
  nonneg := nonneg
  volume := volume
  outside := outside
  cutoff := cutoff
  compact := compact
  observable := observable
  V k := a * RealFlux.components (RealFlux.coeff X Y C f) k
  smooth k := ha.mul (RealFlux.components_smooth (RealFlux.coeff_smooth X Y hC.smooth hf) k)
  divergence y := (RealFlux.divergence_weighted X Y hC.smooth hf (hC.zero y)
    (ha.differentiable one_ne_zero y)).trans (hl y)
  along y := (RealFlux.along_weighted X Y (observable.differentiable one_ne_zero y)
    C f a).trans (hp y)
  error y := (RealFlux.along_weighted X Y (cutoff.differentiable one_ne_zero y)
    C f a).trans (he y)

end Kahler
