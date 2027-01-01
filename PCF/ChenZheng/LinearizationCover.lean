module

public import Kahler.LinearizedTest
public import PCF.ChenZheng.LinearizationChart
public import PCF.ChenZheng.LinearizationGauge
public import PCF.ChenZheng.LinearizationL2
import Mathlib.Tactic.NormNum

/-! # The nonlocal pressure operator on a compact complex cover

The distributional formulation of Chen–Zheng Lemma 5.12 at the
regularity of the cover library. The gauge uses the reference measure.
The test identity and both L² norms use the moving measure.
-/
@[expose] public section
noncomputable section
namespace PCF.ChenZheng
open Kahler ComplexCover MeasureTheory Set
open scoped Topology RealInnerProductSpace

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} (b u : a.Potential)
  {P : M → ℝ} (hp : ∀ i, ContDiffOn ℝ 2 (P ∘ a.e i) (a.e i).source)

/-- The tensor appearing in the right-hand side of (5.6). -/
def pressureTensor : a.Form := (Form.ricci b).diff (Form.hess P hp)

theorem variation_iff (v : a.Test4) (q : M → ℝ) (x : M) :
    IsVariation (u.metric (a.index x) (a.point x))
      (a.hessian P (a.index x) (a.point x)) (b.chartRicci (a.index x) (a.point x))
      (a.hessian v.val (a.index x) (a.point x)) (a.hessian q (a.index x) (a.point x)) ↔
    u.laplacian q x = (pressureTensor b hp).contractTest u v x := by
  rw [IsVariation, MatrixCalculus.relativePair_comm]
  rfl

variable [Fintype κ] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
  {V K C : ℝ}

omit [CompactSpace M] in
private theorem density_transfer (f : M → ℝ) :
    (∫ x, f x * (Real.exp (P x - b.ratio u x) / V) ∂u.volume ν) =
      (∫ x, f x * Real.exp (P x) ∂b.volume ν) / V := by
  rw [b.volume_ratio ν u, integral_exp_density (b.continuous_ratio u), ← integral_div]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    simp only [← mul_div_assoc, mul_left_comm (Real.exp _), ← Real.exp_add, add_sub_cancel]

private theorem density_bound (μ : Measure M) [IsFiniteMeasure μ] (d : C(M,ℝ))
    (hv : 0 < V) (hu : μ.real univ = V) (hm : ∫ x, d x ∂μ = 1)
    (h : ∀ x, 0 ≤ d x ∧ d x ≤ K/V) :
    ‖ContinuousMap.toLp 2 μ ℝ d‖ * ‖ContinuousMap.toLp 2 μ ℝ (1 : C(M,ℝ))‖ ≤ Real.sqrt K := by
  have le : (∫ x, d x^2 ∂μ) ≤ K/V := by
    have i := d.continuous.integrable_of_hasCompactSupport (μ := μ)
      (HasCompactSupport.of_compactSpace _)
    have bnd : (∫ x, d x^2 ∂μ) ≤ ∫ x, K/V * d x ∂μ :=
      integral_mono ((d.continuous.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) (i.const_mul _) fun x => by
          rw [sq]
          exact mul_le_mul_of_nonneg_right (h x).2 (h x).1
    simpa only [integral_const_mul, hm, mul_one] using bnd
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow, test_sq, test_sq]
  simp only [one_apply, one_pow, integral_const, smul_eq_mul, mul_one, hu]
  exact (le_div_iff₀ hv).mp le

include w
include hp in
/-- Convert the exponential gauge to a normalized moving-volume density. -/
theorem pressure_density {φ : M → ℝ} (hφ : b.Represents u φ)
    (hv : 0 < V) (hb : (b.volume ν).real univ = V)
    (hn : (∫ x, Real.exp (P x) ∂b.volume ν) = V)
    (hk : ∀ x, Real.exp (P x - b.ratio u x) ≤ K) :
    letI := u.volume_finite ν
    ∃ d : C(M,ℝ), (∫ x, d x ∂u.volume ν) = 1 ∧
      ‖ContinuousMap.toLp 2 (u.volume ν) ℝ d‖ *
      ‖ContinuousMap.toLp 2 (u.volume ν) ℝ (1 : C(M,ℝ))‖ ≤ Real.sqrt K ∧
      ∀ f : M → ℝ, (∫ x, f x * d x ∂u.volume ν) =
        (∫ x, f x * Real.exp (P x) ∂b.volume ν) / V := by
  let := u.volume_finite ν
  have p := a.continuous_test hp
  let d : C(M,ℝ) := ⟨fun x => Real.exp (P x - b.ratio u x) / V,
    (p.sub (b.continuous_ratio u)).rexp.div_const _⟩
  have hm : (∫ x, d x ∂u.volume ν) = 1 := by
    simpa only [d, one_mul, hn, div_self hv.ne'] using!
      density_transfer (P := P) (V := V) b u ν (fun _ => 1)
  have hu : (u.volume ν).real univ = V := (hφ.mass_real w ν).symm.trans hb
  have h := density_bound (K := K) (u.volume ν) d hv hu hm (fun x =>
    ⟨(div_pos (Real.exp_pos _) hv).le, div_le_div_of_nonneg_right (hk x) hv.le⟩)
  exact ⟨d,hm,h,density_transfer b u ν⟩

/-- For a fixed pair of metrics and pressure, solve the adjoint equation
for every L² direction. C bounds the pointwise norm of Ric(b) − ∂∂̄P,
and K bounds the ratio between the two measures used for normalization.
Neither constant depends on the direction v. -/
theorem weak_pressure {φ : M → ℝ} (hφ : b.Represents u φ)
    (hv : 0 < V) (hb : (b.volume ν).real univ = V)
    (hn : (∫ x, Real.exp (P x) ∂b.volume ν) = V)
    (hk : ∀ x, Real.exp (P x - b.ratio u x) ≤ K) (hc : 0 ≤ C)
    (ht : ∀ x, (pressureTensor b hp).contraction (pressureTensor b hp) u x ≤ C^2) :
    ∃ Q : Lp ℝ 2 (u.volume ν) →L[ℝ] Lp ℝ 2 (u.volume ν),
      ‖Q‖ ≤ Real.sqrt K * C ∧
      (∀ v, ∫ x, Q v x * Real.exp (P x) ∂b.volume ν = 0) ∧
      ∀ v (z : a.Test4), (∫ x, Q v x * u.laplacian z.val x ∂u.volume ν) =
        ∫ x, v x * (pressureTensor b hp).contractTest u z x ∂u.volume ν := by
  let := u.volume_finite ν
  obtain ⟨d,hm,h,hd⟩ := pressure_density b u hp w ν hφ hv hb hn hk
  have hz (z : a.Test4) : (∫ x, (Form.metric u).contractTest u z x ∂u.volume ν) = 0 := by
    simp_rw [Form.contractTest_metric]
    exact u.integral_laplacian w ν (fun i => (z.property i).of_le (by norm_num))
  obtain ⟨Q,hq,g,e⟩ := weak_L2 (u.volume ν) ((Form.metric u).contractTest u)
    ((pressureTensor b hp).contractTest u) d hc
    ((pressureTensor b hp).integral_contractTest_sq_le u w ν ht) hz hm
  refine ⟨Q,hq.trans (mul_le_mul_of_nonneg_right h hc),fun v => ?_, fun v z => ?_⟩
  · have j := (hd (Q v)).symm.trans (g v)
    exact (div_eq_zero_iff.mp j).resolve_right hv.ne'
  · simpa only [Form.contractTest_metric] using e v z

/-- A continuous solution of the test identity satisfies both the L²
estimate and the work estimate when its mean-free part admits one
classical Poisson test. No identification with a unique weak solution
is assumed. Use classical_weak to discharge the test identity. -/
theorem pressure_estimates {φ : M → ℝ} (hφ : b.Represents u φ)
    (hv : 0 < V) (hb : (b.volume ν).real univ = V)
    (hn : (∫ x, Real.exp (P x) ∂b.volume ν) = V)
    (hk : ∀ x, Real.exp (P x - b.ratio u x) ≤ K) (hc : 0 ≤ C)
    (ht : ∀ x, (pressureTensor b hp).contraction (pressureTensor b hp) u x ≤ C^2)
    (v Q : C(M,ℝ)) (hg : (∫ x, Q x * Real.exp (P x) ∂b.volume ν) = 0)
    (hw : ∀ z : a.Test4, (∫ x, Q x * u.laplacian z.val x ∂u.volume ν) =
      ∫ x, v x * (pressureTensor b hp).contractTest u z x ∂u.volume ν)
    (hz : ∃ z : a.Test4, ∃ c : ℝ, ∀ x, Q x = u.laplacian z.val x + c) :
    (∫ x, Q x^2 ∂u.volume ν) ≤ (Real.sqrt K * C)^2 * (∫ x, v x^2 ∂u.volume ν) ∧
    (∫ x, Q x * v x ∂u.volume ν) ≤ Real.sqrt K * C * ∫ x, v x^2 ∂u.volume ν := by
  let := u.volume_finite ν
  obtain ⟨z,c,hz⟩ := hz
  obtain ⟨d,hm,h,hd⟩ := pressure_density b u hp w ν hφ hv hb hn hk
  let j : C(M,ℝ) →L[ℝ] Lp ℝ 2 (u.volume ν) := ContinuousMap.toLp 2 (u.volume ν) ℝ
  let m := innerSL ℝ (j d)
  let D := (Form.metric u).contractTest u z
  let A := (pressureTensor b hp).contractTest u z
  have hD (x) : D x = u.laplacian z.val x := Form.contractTest_metric _ _ _
  have r : m (j 1) = 1 := by
    simp [m, j, MeasureTheory.ContinuousMap.inner_toLp, hm]
  have g : m (j Q) = 0 := by
    simp [m, j, MeasureTheory.ContinuousMap.inner_toLp, hd Q, hg]
  have ort : ⟪j 1, j D⟫ = 0 := by
    simp [j, MeasureTheory.ContinuousMap.inner_toLp, hD]
    exact u.integral_laplacian w ν (fun i => (z.property i).of_le (by norm_num))
  have he : j Q = j D + c • j 1 := by
    rw [← map_smul, ← map_add]
    apply congrArg j
    ext x
    simp [hD, hz]
  have eq : ⟪j D,j Q⟫ = ⟪j A,j v⟫ := by
    simp only [j, MeasureTheory.ContinuousMap.inner_toLp, starRingEnd_apply,
      star_trivial, hD]
    exact hw z
  have ha : ‖j A‖ ≤ C * ‖j D‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).mp
    rw [mul_pow, test_sq, test_sq]
    exact (pressureTensor b hp).integral_contractTest_sq_le u w ν ht z
  have e := weak_single_test hc r g ort he eq ha
  have k : ‖m‖ * ‖j 1‖ ≤ Real.sqrt K := by
    rw [show ‖m‖ = ‖j d‖ from innerSL_apply_norm _ _]
    exact h
  have bq := e.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right k hc)
    (norm_nonneg _))
  constructor
  · have y := pow_le_pow_left₀ (norm_nonneg _) bq 2
    rwa [mul_pow, test_sq, test_sq] at y
  · have y := (real_inner_le_norm (j Q) (j v)).trans
      (mul_le_mul_of_nonneg_right bq (norm_nonneg _))
    rw [mul_assoc (Real.sqrt K * C), ← sq, test_sq, real_inner_comm] at y
    simpa [j, MeasureTheory.ContinuousMap.inner_toLp] using y

end PCF.ChenZheng
