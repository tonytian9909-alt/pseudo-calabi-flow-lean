module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A weighted Dirichlet bound on a complex line

Use the endpoint Sobolev inequality in real dimension two on the
half power and then Cauchy–Schwarz on the support of its derivative.
The area is the ordinary Lebesgue volume of the complex line.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Set
open scoped ENNReal NNReal

namespace PlanarFiber

/-- The Gagliardo–Nirenberg–Sobolev constant here multiplies the square
of the gradient integral. It is independent of the support. -/
theorem sobolev :
    ∃ K : ℝ, 0 < K ∧ ∀ u : ℂ → ℝ, ContDiff ℝ 1 u → HasCompactSupport u →
      (∫ w, u w ^ 2) ≤ K * (∫ w, ‖fderiv ℝ u w‖) ^ 2 := by
  let μ := (volume : Measure ℂ)
  let K := lintegralPowLePowLIntegralFDerivConst μ 2
  refine ⟨max (K : ℝ) 1,zero_lt_one.trans_le (le_max_right _ _),?_⟩
  intro u hu supp
  have dim : Real.HolderConjugate (Module.finrank ℝ ℂ) 2 := by
    simpa only [Complex.finrank_real_complex, Nat.cast_ofNat] using Real.HolderConjugate.two_two
  have bound := lintegral_pow_le_pow_lintegral_fderiv μ hu supp dim
  simp only [ENNReal.rpow_two] at bound
  have hd := hu.continuous_fderiv one_ne_zero
  have finite : (∫⁻ w, ‖fderiv ℝ u w‖ₑ ∂μ) ≠ ⊤ :=
    (hd.integrable_of_hasCompactSupport (supp.fderiv ℝ) (μ := μ)).hasFiniteIntegral.ne
  have realBound := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.pow_ne_top finite)) bound
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_pow] at realBound
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left (K : ℝ) 1) (sq_nonneg _))
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun w => sq_nonneg (u w))
    (hu.continuous.pow 2).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun w => norm_nonneg (fderiv ℝ u w))
      hd.norm.aestronglyMeasurable]
  simpa only [← ofReal_norm, ← ENNReal.ofReal_pow (abs_nonneg _), Real.norm_eq_abs, sq_abs]
    using realBound

/-- Passing to a larger set needs only a finite outer measure since
all integrals can be restricted to the support in the first place. -/
theorem gradient_square {u : ℂ → ℝ} {D : Set ℂ} (hu : ContDiff ℝ 1 u)
    (supp : HasCompactSupport u) (fin : volume D ≠ ⊤) (sub : tsupport u ⊆ D) :
    (∫ w, ‖fderiv ℝ u w‖)^2 ≤ volume.real D * ∫ w, ‖fderiv ℝ u w‖ ^ 2 := by
  let g (w : ℂ) := ‖fderiv ℝ u w‖
  have cg : Continuous g := (hu.continuous_fderiv one_ne_zero).norm
  have cs : HasCompactSupport g := (supp.fderiv ℝ).norm
  let μ := volume.restrict D
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr fin
  have m : MemLp g (ENNReal.ofReal 2) μ := cg.memLp_of_hasCompactSupport cs
  have bound := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all _ fun _ => zero_le_one) (ae_of_all _ fun _ => norm_nonneg _) (memLp_const (1:ℝ)) m
  have zero (w : ℂ) (hw : w ∉ D) : g w = 0 := by
    apply norm_eq_zero.mpr
    exact Function.notMem_support.mp (fun h => hw (sub (support_fderiv_subset ℝ h)))
  simp only [μ,one_mul,one_pow,Real.rpow_two,setIntegral_const,smul_eq_mul,mul_one,
    ← Real.sqrt_eq_rpow] at bound
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero zero,
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (f := fun w => g w ^ 2) (fun w hw => by simp [zero w hw])] at bound
  have sq := pow_le_pow_left₀ (integral_nonneg (fun w => norm_nonneg (fderiv ℝ u w))) bound 2
  rwa [mul_pow,Real.sq_sqrt measureReal_nonneg,Real.sq_sqrt
    (integral_nonneg fun w => sq_nonneg (g w))] at sq

/-- The real power n/2 is C¹ on the whole real line, including zero.
The equality at n=2 retains the factor χ⁰=1. -/
theorem half_power {n : ℕ} (hn : 2 ≤ n) {χ : ℂ → ℝ}
    (hc : ContDiff ℝ 1 χ) (pos : ∀ x, 0 ≤ χ x) :
    let p : ℝ := n / 2
    let u : ℂ → ℝ := fun x => χ x ^ p
    ContDiff ℝ 1 u ∧ tsupport u ⊆ tsupport χ ∧
    (∀ x, u x ^ 2 = χ x ^ n) ∧
    ∀ x, ‖fderiv ℝ u x‖^2 = p^2 * (χ x ^ (n-2) * ‖fderiv ℝ χ x‖^2) := by
  intro p u
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 1 ≤ p := by unfold p; linarith
  have reg : ContDiff ℝ 1 (fun x : ℝ => x ^ p) := by
    simpa using Real.contDiff_rpow_const_of_le (n := 1) (p := p) (by simpa using hp)
  refine ⟨reg.comp hc,tsupport_comp_subset (g := fun x : ℝ => x ^ p)
    (Real.zero_rpow (zero_lt_one.trans_le hp).ne') χ,?_,?_⟩
  · intro x
    unfold u
    rw [← Real.rpow_mul_natCast (pos x), show p * ((2:ℕ):ℝ) = n by unfold p; push_cast; ring,
      Real.rpow_natCast]
  intro x
  have dx := ((hc.differentiable one_ne_zero x).hasFDerivAt.rpow_const (Or.inr hp)).fderiv
  unfold u
  rw [dx,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,mul_pow,
    ← Real.rpow_mul_natCast (pos x),
    show (p - 1) * ((2:ℕ):ℝ) = ((n-2:ℕ):ℝ) by
      rw [Nat.cast_sub hn]; unfold p; push_cast; ring,
    Real.rpow_natCast,mul_assoc]

end PlanarFiber

/-- Uniform weighted Poincaré estimate on a planar fiber.
The area can be taken in any set of finite outer volume containing
the support, independently of its boundary regularity. -/
theorem planar_fiber (n : ℕ) (hn : 2 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ {χ : ℂ → ℝ} {D : Set ℂ}, ContDiff ℝ 1 χ → HasCompactSupport χ →
      (∀ w, 0 ≤ χ w) → volume D ≠ ⊤ → tsupport χ ⊆ D →
      (∫ w, χ w ^ n) ≤ C * volume.real D * ∫ w, χ w ^ (n-2) * ‖fderiv ℝ χ w‖^2 := by
  obtain ⟨K,hK,est⟩ := PlanarFiber.sobolev
  have hn' : 0 < n := zero_lt_two.trans_le hn
  let p : ℝ := n / 2
  refine ⟨K * p^2,by unfold p; positivity,?_⟩
  intro χ D hc hs hp fin sub
  let u := fun x => χ x ^ p
  obtain ⟨reg,supp,square,deriv⟩ := PlanarFiber.half_power hn hc hp
  have compact : HasCompactSupport u := hs.of_isClosed_subset (isClosed_tsupport u) supp
  have bound := (est u reg compact).trans (mul_le_mul_of_nonneg_left
    (PlanarFiber.gradient_square reg compact fin (supp.trans sub)) hK.le)
  rw [funext square,funext deriv,integral_const_mul] at bound
  exact bound.trans_eq (by unfold p; ring)

end Kahler
