module

public import Kahler.RealDifferential
public import Kahler.SmoothPotential
public import Kahler.RiemannianVolume
public import Mathlib.MeasureTheory.Integral.Average
import Kahler.CoverPartition
import Kahler.ChartMollify
import Kahler.ProductGeometry.ProductVolume
import Kahler.RealEnergy
import Kahler.CoverResolvent
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A two-point estimate implies L¹ Poincaré for C² tests

The first implication works on a finite measure space. To pass from
smooth tests to twice differentiable tests on a compact manifold we
approximate both the function and its Laplacian, then use Green's identity.
The integration sets may differ and the Poincaré constant is unchanged.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Set

section
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {f g : X → ℝ}

/-- On any finite measure space the two-point estimate bounds the
mean oscillation with one factor of the mass, including mass zero. -/
theorem integral_abs_sub_average_le_pair (hg : Integrable g μ) :
    μ.real univ * (∫ x, |g x - (⨍ y, g y ∂μ)| ∂μ) ≤
      ∫ x, ∫ y, |g x - g y| ∂μ ∂μ := by
  rw [← integral_const_mul]
  have pair : Integrable (fun z : X × X => |g z.1 - g z.2|) (μ.prod μ) :=
    ((hg.comp_fst μ).sub (hg.comp_snd μ)).abs
  apply integral_mono ((hg.sub (integrable_const _)).abs.const_mul _) pair.integral_prod_left
  intro x
  have h := abs_integral_le_integral_abs (μ := μ) (f := fun y => g x - g y)
  rw [integral_sub (integrable_const _) hg, ← integral_average μ g,
    integral_const, integral_const, smul_eq_mul, smul_eq_mul, ← mul_sub, abs_mul,
    abs_of_nonneg measureReal_nonneg] at h
  exact h

/-- The centering set and the region controlling the derivative may differ. -/
theorem setIntegral_poincare_of_pair {D : Set X} (hd : 0 < μ.real D)
    (hg : IntegrableOn g D μ) {B : ℝ}
    (pair : (∫ x in D, ∫ y in D, |g x - g y| ∂μ ∂μ) ≤ μ.real D * B) :
    (∫ x in D, |g x - (⨍ y in D, g y ∂μ)| ∂μ) ≤ B := by
  have h := integral_abs_sub_average_le_pair (μ := μ.restrict D) hg
  rw [measureReal_restrict_apply_univ] at h
  exact le_of_mul_le_mul_left (h.trans pair) hd

private theorem oscillation_approx {D : Set X} (hd : 0 < μ.real D)
    (hf : Integrable f μ) (hg : Integrable g μ) {ε : ℝ} (near : ∀ x, |f x - g x| ≤ ε) :
    (∫ x in D, |g x - (⨍ y in D, g y ∂μ)| ∂μ) ≤
      (∫ x in D, |f x - (⨍ y in D, f y ∂μ)| ∂μ) + μ.real D * (2 * ε) := by
  have nz := (measureReal_ne_zero_iff (measure_ne_top μ D)).mp hd.ne'
  have mean : |(⨍ y in D, f y ∂μ) - (⨍ y in D, g y ∂μ)| ≤ ε := by
    rw [← setAverage_sub hf.integrableOn hg.integrableOn]
    obtain ⟨x,_,lx⟩ := exists_le_setAverage nz (measure_ne_top μ D) (hf.sub hg).integrableOn
    obtain ⟨y,_,uy⟩ := exists_setAverage_le nz (measure_ne_top μ D) (hf.sub hg).integrableOn
    exact abs_le.mpr ⟨(abs_le.mp (near x)).1.trans lx, uy.trans (abs_le.mp (near y)).2⟩
  have ii : IntegrableOn (fun x => |f x - (⨍ y in D, f y ∂μ)|) D μ :=
    (hf.sub (integrable_const _)).abs.integrableOn
  rw [← smul_eq_mul, ← setIntegral_const, ← integral_add ii (integrable_const _)]
  refine integral_mono (hg.sub (integrable_const _)).abs.integrableOn
    (ii.add (integrable_const _)) fun x => ?_
  change |g x - _| ≤ |f x - _| + _
  obtain ⟨a,b⟩ := abs_le.mp (near x)
  obtain ⟨c,d⟩ := abs_le.mp mean
  have t := abs_le.mp (le_refl |f x - (⨍ y in D, f y ∂μ)|)
  exact abs_le.mpr ⟨by linarith only [a,b,c,d,t.1], by linarith only [a,b,c,d,t.2]⟩

end

namespace ComplexCover
open Manifold
open scoped ContDiff Manifold ENNReal

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X]
  {a : ComplexCover ι κ X}

namespace Potential
variable (k : a.Potential) {f g : X → ℝ}

theorem differentialNorm_le_add_sub (hf : a.Twice f) (hg : a.Twice g) (x : X) :
    k.differentialNorm f x ≤ k.differentialNorm g x + k.differentialNorm (f - g) x := by
  have hs : a.Twice (f - g) := fun i => (hf i).sub (hg i)
  rw [k.differentialNorm_eq hf, k.differentialNorm_eq hg, k.differentialNorm_eq hs]
  have nn (u : X → ℝ) := mul_nonneg (Real.sqrt_nonneg 2) (k.length_nonneg u x)
  refine (k.speed_bound_iff hf x (add_nonneg (nn _) (nn _))).mp fun v => ?_
  have d {u : X → ℝ} (hu : a.Twice u) :=
    ((hu _).contDiffAt ((a.e _).open_source.mem_nhds (a.point_mem x))).differentiableAt (by norm_num)
  have sub := (k.speed_bound_iff hs x (nn _)).mpr le_rfl v
  rw [show (f - g) ∘ a.e (a.index x) = f ∘ a.e (a.index x) - g ∘ a.e (a.index x) from rfl,
    fderiv_sub (d hf) (d hg)] at sub
  rw [add_mul, add_comm]
  refine le_trans ?_ (add_le_add sub ((k.speed_bound_iff hg x (nn _)).mpr le_rfl v))
  exact (congrArg abs (sub_add_cancel _ _).symm).trans_le (abs_add_le _ _)

variable [CompactSpace X] [Fintype κ] [MeasurableSpace X] [BorelSpace X]

/-- On the whole manifold, C⁰ control of h and Δh gives L¹ control of
the real differential. Only an upper bound is needed for approximation. -/
theorem integral_differentialNorm_le (hf : a.Twice f) {ε : ℝ} (he : 0 < ε)
    (cap : ∀ x, |f x| ≤ ε) (lap : ∀ x, |k.laplacian f x| ≤ ε) :
    (∫ x, k.differentialNorm f x ∂k.riemannianVolume) ≤
      2 * ε * k.riemannianVolume.real univ := by
  let μ := k.riemannianVolume
  let := k.riemannianVolume_finite
  let d := k.differentialNorm f
  have ci : Continuous d :=
    k.continuous_differentialNorm (fun i => (hf i).of_le (by norm_num))
  have int {u : X → ℝ} (c : Continuous u) : Integrable u μ :=
    c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have green : (∫ x, f x * k.laplacian f x ∂μ) = -(∫ x, k.gradEnergy f x ∂μ) := by
    unfold μ
    rw [k.riemannianVolume_eq, integral_smul_measure, integral_smul_measure,
      k.integral_gradEnergy hf a.cutoffs MeasureTheory.volume, smul_neg]
  have upper : (∫ x, k.gradEnergy f x ∂μ) ≤ μ.real univ * ε ^ 2 := by
    rw [← neg_neg (∫ x, k.gradEnergy f x ∂μ), ← green, ← integral_neg, ← smul_eq_mul,
      ← integral_const]
    refine integral_mono (int ((a.continuous_test hf).mul (k.continuous_laplacian hf)).neg)
      (integrable_const _) fun x => ?_
    refine (neg_le_abs _).trans ?_
    rw [abs_mul, sq]
    exact mul_le_mul (cap x) (lap x) (abs_nonneg _) he.le
  have point (x : X) : 2 * ε * d x ≤ ε ^ 2 + 2 * k.gradEnergy f x := by
    have sqd : d x ^ 2 = 2 * k.gradEnergy f x := by
      rw [show d x = _ from k.differentialNorm_eq hf x, mul_pow, Real.sq_sqrt zero_le_two,
        k.length_energy]
    nlinarith only [sqd, sq_nonneg (d x - ε)]
  have h := integral_mono ((int ci).const_mul (2 * ε))
    ((integrable_const _).add ((int (k.continuous_gradEnergy hf)).const_mul 2)) point
  simp only [Pi.add_apply] at h
  rw [integral_const_mul, integral_add (integrable_const _)
    ((int (k.continuous_gradEnergy hf)).const_mul 2), integral_const,
    smul_eq_mul, integral_const_mul] at h
  change (∫ x, d x ∂μ) ≤ 2 * ε * μ.real univ
  apply le_of_mul_le_mul_left _ (show 0 < 2 * ε by positivity)
  linarith only [h,upper,mul_nonneg (measureReal_nonneg (μ := μ) (s := univ)) (sq_nonneg ε)]

/-- Pass an L¹ Poincaré estimate from smooth to C² test functions.
The constant is unchanged, even when D and E are different sets. -/
theorem poincare_of_smooth {D E : Set X} (hd : 0 < k.riemannianVolume.real D)
    {C : ℝ} (hc : 0 ≤ C)
    (smooth : ∀ f, a.SmoothScalar f →
      (∫ x in D, |f x - (⨍ y in D, f y ∂k.riemannianVolume)| ∂k.riemannianVolume) ≤
        C * ∫ x in E, k.differentialNorm f x ∂k.riemannianVolume)
    (hg : a.Twice g) :
    (∫ x in D, |g x - (⨍ y in D, g y ∂k.riemannianVolume)| ∂k.riemannianVolume) ≤
      C * ∫ x in E, k.differentialNorm g x ∂k.riemannianVolume := by
  let μ := k.riemannianVolume
  let := k.riemannianVolume_finite
  have int {u : X → ℝ} (h : a.Twice u) : Integrable u μ :=
    (a.continuous_test h).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have dint {u : X → ℝ} (h : a.Twice u) : Integrable (k.differentialNorm u) μ :=
    (k.continuous_differentialNorm (fun i => (h i).of_le (by norm_num))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  let A := C * 2 * μ.real univ + 2 * μ.real D
  have hp : 0 < A :=
    add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg hc zero_le_two) measureReal_nonneg)
      (mul_pos zero_lt_two hd)
  let ε := δ / A
  have he : 0 < ε := div_pos hδ hp
  obtain ⟨f,sm,near,lap⟩ := a.approximate_laplacians_smooth (fun _ : Unit => k) hg he
  have hf : a.Twice f := fun i => (sm i).of_le (by simp)
  have hs : a.Twice (f - g) := fun i => (hf i).sub (hg i)
  have small := k.integral_differentialNorm_le hs he near (fun x => by
    have d := k.laplacian_linear hf hg 1 (-1) x
    simp only [one_mul, neg_one_mul, ← sub_eq_add_neg] at d
    exact (congrArg abs d).trans_le (lap () x))
  have deriv : (∫ x in E, k.differentialNorm f x ∂μ) ≤
      (∫ x in E, k.differentialNorm g x ∂μ) + 2 * ε * μ.real univ := by
    have bound := integral_mono ((dint hf).integrableOn (s := E))
      (((dint hg).add (dint hs)).integrableOn) (k.differentialNorm_le_add_sub hf hg)
    rw [integral_add' (dint hg).integrableOn (dint hs).integrableOn] at bound
    exact bound.trans (add_le_add le_rfl ((setIntegral_le_integral
      (dint hs) (ae_of_all _ fun x => by
        change 0 ≤ k.differentialNorm (f - g) x
        rw [k.differentialNorm_eq hs]
        exact mul_nonneg (Real.sqrt_nonneg _) (k.length_nonneg _ _))).trans small))
  refine (oscillation_approx hd (int hf) (int hg) near).trans
    ((add_le_add ((smooth f sm).trans (mul_le_mul_of_nonneg_left deriv hc)) le_rfl).trans ?_)
  have eq : A * ε = δ := mul_div_cancel₀ _ hp.ne'
  unfold A at eq
  change C * ((∫ x in E, k.differentialNorm g x ∂μ) + 2 * ε * μ.real univ) + μ.real D * (2 * ε) ≤
    C * (∫ x in E, k.differentialNorm g x ∂μ) + δ
  linarith only [eq]

end Potential
end ComplexCover
end Kahler
