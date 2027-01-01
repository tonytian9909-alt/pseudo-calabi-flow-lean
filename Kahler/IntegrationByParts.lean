module

public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

/-! # Scalar tests against the divergence of a flux

In a chart the flux can contain a varying matrix, a volume density and a
cutoff. Only its components and directional derivatives occur here.
-/
@[expose] public section
noncomputable section
namespace Kahler
open MeasureTheory Measure Set Filter
open scoped Topology

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
  {μ : Measure X} {u lap pair : X → ℝ}

/-- Green's formula for a scalar observable u, a divergence lap, and
the contraction pair of du against the flux. In the simplest case the
flux is ∇u and the contraction is |∇u|². A different flux can have either
sign. Only differentiability at the values of u is required. -/
def Green (μ : Measure X) (u lap pair : X → ℝ) : Prop :=
  ∀ f f' : ℝ → ℝ, (∀ x, HasDerivAt f (f' (u x)) (u x)) → Continuous (f' ∘ u) →
    (∫ x, f (u x) * lap x ∂μ) = -∫ x, f' (u x) * pair x ∂μ

namespace Green

/-- Testing a divergence by the constant one removes the gradient term. -/
theorem integral_eq_zero (h : Green μ u lap pair) :
    (∫ x, lap x ∂μ) = 0 := by
  have e := h (fun _ => 1) (fun _ => 0) (fun _ => hasDerivAt_const _ _) continuous_const
  simpa only [one_mul, zero_mul, integral_zero, neg_zero] using e

/-- Real powers at strictly positive u, including negative powers. -/
theorem rpow (h : Green μ u lap pair) (cu : Continuous u) (hu : ∀ x, 0 < u x) (q : ℝ) :
    (∫ x, u x ^ q * lap x ∂μ) = -q * ∫ x, u x ^ (q-1) * pair x ∂μ := by
  have ht := h (fun y => y ^ q) (fun y => q * y ^ (q-1))
    (fun x => Real.hasDerivAt_rpow_const (.inl (hu x).ne'))
    (continuous_const.mul (cu.rpow_const fun x => .inl (hu x).ne'))
  simpa only [mul_assoc, integral_const_mul, neg_mul] using ht

/-- Shift by a positive constant before using a power whose derivative
may be singular at zero. No lower bound on u is needed. -/
theorem shifted_rpow (h : Green μ u lap pair) (cu : Continuous u)
    (hu : ∀ x, 0 ≤ u x) {ε : ℝ} (he : 0 < ε) (q : ℝ) :
    (∫ x, (u x + ε) ^ q * lap x ∂μ) = -q * ∫ x, (u x + ε) ^ (q-1) * pair x ∂μ := by
  have hp (x : X) : 0 < u x + ε := add_pos_of_nonneg_of_pos (hu x) he
  have ht := h (fun y => (y + ε) ^ q) (fun y => q * (y + ε) ^ (q-1))
    (fun x => by simpa only [one_mul] using
      (((hasDerivAt_id' (u x)).add_const ε).rpow_const (p := q) (.inl (hp x).ne')))
    (continuous_const.mul ((cu.add continuous_const).rpow_const fun x => .inl (hp x).ne'))
  simpa only [mul_assoc, integral_const_mul, neg_mul] using ht

/-- For p ≥ 2 the full power identity holds at the zero set as well. -/
theorem power (h : Green μ u lap pair) (cu : Continuous u) {p : ℝ} (hp : 2 ≤ p) :
    -(∫ x, u x ^ (p-1) * lap x ∂μ) = (p-1) * ∫ x, u x ^ (p-2) * pair x ∂μ := by
  have ht := h (fun y => y ^ (p-1)) (fun y => (p-1) * y ^ (p-1-1))
    (fun _ => Real.hasDerivAt_rpow_const (.inr (by linarith)))
    (continuous_const.mul (cu.rpow_const fun _ => .inr (by linarith)))
  rw [ht, neg_neg, show p-1-1 = p-2 by ring]
  simp only [mul_assoc, integral_const_mul]

/-- At 1 < p < 2, use only the sign of the shifted Dirichlet integral.
Continuity of the left hand side lets us pass to the limit without
assuming integrability of a singular power at u = 0. -/
theorem power_nonneg [CompactSpace X] [OpensMeasurableSpace X] [IsFiniteMeasure μ]
    (h : Green μ u lap pair) (cu : Continuous u) (cl : Continuous lap)
    (hu : ∀ x, 0 ≤ u x) (hpair : ∀ x, 0 ≤ pair x) {p : ℝ} (hp : 1 < p) :
    0 ≤ -(∫ x, u x ^ (p-1) * lap x ∂μ) := by
  let F (ε : ℝ) (x : X) := (u x + ε) ^ (p-1) * lap x
  have hc : Continuous F.uncurry :=
    (((cu.comp continuous_snd).add continuous_fst).rpow_const
      fun _ => .inr (sub_nonneg.mpr hp.le)).mul (cl.comp continuous_snd)
  have hi : Continuous (fun ε => -(∫ x, F ε x ∂μ)) := by
    simpa only [setIntegral_univ] using!
      (continuous_parametric_integral_of_continuous (μ := μ) hc isCompact_univ).neg
  have hlim : Tendsto (fun ε => -(∫ x, F ε x ∂μ)) (𝓝[>] 0)
      (𝓝 (-(∫ x, u x ^ (p-1) * lap x ∂μ))) := by
    simpa only [F, add_zero] using hi.continuousAt.continuousWithinAt
      (x := 0) (s := Ioi 0) |>.tendsto
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with ε he
  dsimp only [F]
  rw [h.shifted_rpow cu hu he, neg_mul, neg_neg]
  exact mul_nonneg (sub_nonneg.mpr hp.le) (integral_nonneg fun x =>
    mul_nonneg (Real.rpow_nonneg (add_nonneg (hu x) (le_of_lt he)) _) (hpair x))

section Local

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [IsAddHaarMeasure ν]

/-- Integration by parts for compactly supported flux in a coordinate
space. The directions need not be orthogonal. A volume density can be
included in the components V i before taking the divergence. -/
theorem of_flux [Fintype ι] {u : E → ℝ} (v : ι → E) (V : ι → E → ℝ)
    (hu : ContDiff ℝ 1 u) (hV : ∀ i, ContDiff ℝ 1 (V i)) (hs : ∀ i, HasCompactSupport (V i)) :
    Green ν u (fun x => ∑ i, fderiv ℝ (V i) x (v i))
      (fun x => ∑ i, fderiv ℝ u x (v i) * V i x) := by
  intro f df hf hdf
  have hd (x : E) := (hf x).comp_hasFDerivAt x
    ((hu.differentiable one_ne_zero x).hasFDerivAt)
  have cf : Continuous (f ∘ u) := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have left (i : ι) : Integrable (fun x => f (u x) * fderiv ℝ (V i) x (v i)) ν :=
    (cf.mul (((hV i).continuous_fderiv one_ne_zero).clm_apply
      continuous_const)).integrable_of_hasCompactSupport
        ((hs i).fderiv_apply ℝ (v i)).mul_left
  have right (i : ι) : Integrable (fun x => df (u x) * (fderiv ℝ u x (v i) * V i x)) ν :=
    (hdf.mul (((hu.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
      (hV i).continuous)).integrable_of_hasCompactSupport (hs i).mul_left.mul_left
  simp only [Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => left i), integral_finsetSum _ (fun i _ => right i),
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have ider (x : E) : fderiv ℝ (f ∘ u) x (v i) = df (u x) * fderiv ℝ u x (v i) := by
    rw [(hd x).fderiv]
    rfl
  have hi : Integrable (fun x => fderiv ℝ (f ∘ u) x (v i) * V i x) ν := by
    simpa only [ider, mul_assoc] using right i
  have hi' : Integrable (fun x => (f ∘ u) x * V i x) ν :=
    (cf.mul (hV i).continuous).integrable_of_hasCompactSupport (hs i).mul_left
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hi (left i) hi'
    (fun x _ => (hd x).differentiableAt) (fun x _ => (hV i).differentiable one_ne_zero x)
  simpa only [ider, mul_assoc, Function.comp_apply] using h

end Local

end Green
end Kahler

