module

public import Kahler.RealEnergy
public import Kahler.Sobolev.MovingPoincare
import Kahler.IntegralGram
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # All finite moments from a centered surface Sobolev inequality

Apply the W^{1,1} to L² estimate to signed integer powers. The variance
and the squared mean are estimated separately. The recurrence keeps
the energy homogeneous, including when it vanishes. Only at the last
step do we lower the exponent on the probability space.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MeasureTheory

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [TopologicalSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
  {a : ComplexCover ι κ X} (b : a.Potential)

/-- Both integrals use the fixed Riemannian probability measure. -/
def SurfaceCentered : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ f : X → ℝ,
    (∀ i, ContDiffOn ℝ 1 (f ∘ a.e i) (a.e i).source) →
    (∫ y, (f y - ∫ z, f z ∂b.riemannianProbability)^2 ∂b.riemannianProbability) ≤
      C * (∫ y, b.differentialNorm f y ∂b.riemannianProbability)^2

omit [Fintype κ] [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X] in
theorem differentialNorm_pow_succ {f : X → ℝ}
    (hf : ∀ i, ContDiffOn ℝ 1 (f ∘ a.e i) (a.e i).source) (n : ℕ) (x : X) :
    b.differentialNorm (fun y => f y ^ (n+1)) x =
      ((n : ℝ) + 1) * |f x ^ n| * b.differentialNorm f x := by
  have d : HasDerivAt (fun t : ℝ => t^(n+1)) (((n : ℝ)+1) * f x^n) (f x) := by
    simpa only [Nat.cast_succ, Nat.add_sub_cancel, mul_one]
      using! (hasDerivAt_id' (f x)).fun_pow (n+1)
  refine (b.differentialNorm_comp hf x (contDiff_id.pow _) d).trans ?_
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1)]

variable {b}

private theorem power_step {u : X → ℝ}
    (hu : ∀ i, ContDiffOn ℝ 1 (u ∘ a.e i) (a.e i).source)
    {C : ℝ} (hC : 0 ≤ C) (n : ℕ)
    (center : (∫ x, (u x ^ (n+1) - ∫ y, u y ^ (n+1) ∂b.riemannianProbability)^2
      ∂b.riemannianProbability) ≤ C *
        (∫ x, b.differentialNorm (fun y => u y ^ (n+1)) x ∂b.riemannianProbability)^2)
    (second : (∫ x, u x ^ 2 ∂b.riemannianProbability) ≤ C * b.realEnergy u) :
    (∫ x, (u x ^ (n+1))^2 ∂b.riemannianProbability) ≤
      C * (((n : ℝ)+1)^2 + 1) * (∫ x, (u x ^ n)^2 ∂b.riemannianProbability) * b.realEnergy u := by
  let μ := b.riemannianProbability
  let := a.realAtlas
  have cu := (contMDiff_of_charts hu).continuous
  have cd := b.continuous_differentialNorm hu
  have int {g : X → ℝ} (cg : Continuous g) : Integrable g μ :=
    cg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have lower := int ((cu.pow n).pow 2)
  have derivative := integral_gram lower (int (cd.pow 2)) (int ((cu.pow n).abs.mul cd))
    (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
    (fun _ => by simp only [Pi.mul_apply,Pi.pow_apply,mul_pow,sq_abs,le_refl])
  have mean := integral_gram lower (int (cu.pow 2)) (int (cu.pow (n+1)))
    (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
    (fun _ => by simp only [Pi.pow_apply,pow_succ _ n,mul_pow,le_refl])
  simp only [Pi.pow_apply,Pi.mul_apply] at derivative mean
  have mean' := mean.trans (mul_le_mul_of_nonneg_left second
    (integral_nonneg fun _ => sq_nonneg _))
  simp_rw [b.differentialNorm_pow_succ hu, mul_assoc ((n : ℝ)+1)] at center
  have cp : Continuous (fun x => u x ^ (n+1)) := cu.pow _
  rw [integral_const_mul, mul_pow, shifted_square cp] at center
  have var := center.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left derivative (sq_nonneg _)) hC)
  unfold realEnergy at mean' ⊢
  dsimp only [μ] at var mean'
  linarith only [var,mean']

omit [Nonempty X] in
/-- Lower the exponent of the squared observable. This comparison also
applies below exponent one and uses no triangle inequality. -/
private theorem lower_power {μ : Measure X} [IsProbabilityMeasure μ] {u : X → ℝ}
    (hu : Continuous u) {q : ℝ} (hq : 0 < q) {n : ℕ} (hn : q ≤ n) :
    moment μ (2*q) (fun x => |u x|) ^ q⁻¹ ≤ (∫ x, (u x ^ n)^2 ∂μ) ^ (n : ℝ)⁻¹ := by
  let g (x : X) := (u x)^2
  have cg : Continuous g := hu.pow 2
  have mem : MemLp g (ENNReal.ofReal n) μ :=
    cg.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have cmp : lpNorm g (ENNReal.ofReal q) μ ≤ lpNorm g (ENNReal.ofReal n) μ :=
    ENNReal.toReal_mono mem.eLpNorm_ne_top
      (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hn))
  have pos := hq.trans_le hn
  rw [lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.mpr hq).ne'
      ENNReal.ofReal_ne_top mem.aestronglyMeasurable, ENNReal.toReal_ofReal hq.le,
    lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.mpr pos).ne'
      ENNReal.ofReal_ne_top mem.aestronglyMeasurable, ENNReal.toReal_ofReal pos.le] at cmp
  rw [← moment_sq (fun x => abs_nonneg (u x))]
  simpa only [moment,g,Real.norm_eq_abs,abs_pow,sq_abs,
    Real.rpow_natCast, ← pow_mul, Nat.mul_comm 2 n] using cmp

/-- A single centered inequality gives all positive finite moments. The
constant is chosen before the test function, with no lower energy cutoff. -/
theorem SurfaceCentered.moments (h : b.SurfaceCentered) {q : ℝ} (hq : 0 < q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : X → ℝ,
      (∀ i, ContDiffOn ℝ 1 (f ∘ a.e i) (a.e i).source) →
      (moment b.riemannianProbability (2*q)
        (fun x => |f x - ∫ y, f y ∂b.riemannianProbability|)) ^ q⁻¹ ≤ C * b.realEnergy f := by
  obtain ⟨C,hC,center⟩ := h
  let := a.realAtlas
  obtain ⟨n,hn⟩ := exists_nat_gt q
  have pos : n ≠ 0 := (Nat.cast_pos.mp (hq.trans hn)).ne'
  let A (m : ℕ) := ∏ i ∈ Finset.range m, C * (((i : ℝ)+1)^2 + 1)
  have ha (m : ℕ) : 0 ≤ A m := Finset.prod_nonneg fun _ _ => by positivity
  refine ⟨(A n) ^ (n : ℝ)⁻¹, Real.rpow_nonneg (ha _) _,fun f hf => ?_⟩
  let μ := b.riemannianProbability
  let m := ∫ y, f y ∂μ
  let u (x : X) := f x - m
  have hu (i) : ContDiffOn ℝ 1 (u ∘ a.e i) (a.e i).source := (hf i).sub contDiffOn_const
  have en : b.realEnergy u = b.realEnergy f := by
    simpa only [one_mul,one_pow] using b.realEnergy_affine hf 1 m
  have he : 0 ≤ b.realEnergy u := integral_nonneg fun _ => sq_nonneg _
  have second : (∫ x, u x ^ 2 ∂μ) ≤ C * b.realEnergy u := by
    rw [en]
    have cd := b.continuous_differentialNorm hf
    have cs := integral_gram (integrable_const (μ := μ) (1 : ℝ))
      ((cd.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (cd.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (fun _ => zero_le_one) (fun _ => sq_nonneg _) (fun _ => by rw [one_mul,Pi.pow_apply])
    rw [integral_const, probReal_univ, one_smul, one_mul] at cs
    exact (center f hf).trans (mul_le_mul_of_nonneg_left cs hC)
  have all (j : ℕ) : (∫ x, (u x ^ j)^2 ∂μ) ≤ A j * b.realEnergy u ^ j := by
    induction j with
    | zero => simp [A]
    | succ j ih =>
      refine (power_step hu hC j (center _ (fun i => (hu i).pow _)) second).trans ?_
      have hp : 0 ≤ C * (((j : ℝ)+1)^2 + 1) := by positivity
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ih hp) he).trans_eq ?_
      rw [show A (j+1) = A j * (C * (((j : ℝ)+1)^2 + 1)) from Finset.prod_range_succ _ _,
        pow_succ]
      ring
  refine (lower_power (contMDiff_of_charts hu).continuous hq hn.le).trans ?_
  refine (Real.rpow_le_rpow (integral_nonneg fun _ => sq_nonneg _) (all n) (by positivity)).trans_eq ?_
  rw [Real.mul_rpow (ha _) (pow_nonneg he _), Real.pow_rpow_inv_natCast he pos, en]

end Kahler.ComplexCover.Potential
