module

public import Kahler.WeakDbar
public import Mathlib.Analysis.Distribution.Distribution
import Mathlib.Tactic.Ring

/-! # The coordinate ∂̄ operator on distributions

Mathlib uses real test functions for complex-valued distributions. Extend evaluation
to complex tests by linearity, without conjugation. This gives the same sign and factor
of two as the bilinear weak equations in `Kahler.WeakDbar`.

For a general measure ν the distribution being differentiated is the density F ν.
In Lebesgue coordinates this is the ordinary distributional derivative of F.
-/
@[expose] public section
noncomputable section
namespace Kahler
open MeasureTheory TopologicalSpace ComplexCoordinates ComplexHessian
open scoped Distributions

section ComplexTests
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Opens E}

/-- Evaluation of a complex-valued distribution on a complex test. -/
def distributionPair (T : 𝓓'(Ω, ℂ)) (ψ : 𝓓(Ω, ℂ)) : ℂ :=
  T (TestFunction.postcompCLM Complex.reCLM ψ) +
    Complex.I * T (TestFunction.postcompCLM Complex.imCLM ψ)

theorem distribution_eq_iff_pair {S T : 𝓓'(Ω, ℂ)} :
    S = T ↔ ∀ ψ : 𝓓(Ω, ℂ), distributionPair S ψ = distributionPair T ψ := by
  constructor
  · rintro rfl ψ
    rfl
  intro h
  ext φ : 1
  let ψ := TestFunction.postcompCLM Complex.ofRealCLM φ
  have hr : TestFunction.postcompCLM Complex.reCLM ψ = φ :=
    TestFunction.ext fun _ => Complex.ofReal_re _
  have hi : TestFunction.postcompCLM Complex.imCLM ψ = 0 :=
    TestFunction.ext fun x => Complex.ofReal_im (φ x)
  simpa only [distributionPair, hr, hi, map_zero, mul_zero, add_zero] using h ψ

theorem distributionPair_add (S T : 𝓓'(Ω, ℂ)) (ψ : 𝓓(Ω, ℂ)) :
    distributionPair (S + T) ψ = distributionPair S ψ + distributionPair T ψ := by
  simp only [distributionPair, add_apply]
  ring

theorem distributionPair_smul (a : ℂ) (T : 𝓓'(Ω, ℂ)) (ψ : 𝓓(Ω, ℂ)) :
    distributionPair (a • T) ψ = a * distributionPair T ψ := by
  simp only [distributionPair, smul_apply, smul_eq_mul]
  ring

private theorem test_line_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (v : E) (ψ : 𝓓(Ω, F)) (x : E) :
    (TestFunction.lineDerivCLM ℝ v ψ : 𝓓(Ω, F)) x = fderiv ℝ ψ x v := by
  rw [TestFunction.lineDerivCLM_eq_fderivCLM, TestFunction.fderivCLM_apply, ite_eq_left le_top]

private theorem test_line_postcomp (L : ℂ →L[ℝ] ℝ) (v : E) (ψ : 𝓓(Ω, ℂ)) :
    TestFunction.lineDerivCLM ℝ v (TestFunction.postcompCLM L ψ) =
      TestFunction.postcompCLM L (TestFunction.lineDerivCLM ℝ v ψ : 𝓓(Ω, ℂ)) := by
  apply TestFunction.ext
  intro x
  rw [test_line_apply, TestFunction.postcompCLM_apply, TestFunction.postcompCLM_apply,
    Function.comp_apply, test_line_apply, fderiv_comp x L.differentiableAt
      (ψ.contDiff.differentiable (by simp) x), L.fderiv, ContinuousLinearMap.comp_apply]

theorem distributionPair_line (v : E) (T : 𝓓'(Ω, ℂ)) (ψ : 𝓓(Ω, ℂ)) :
    distributionPair (Distribution.lineDerivCLM v T) ψ =
      -distributionPair T (TestFunction.lineDerivCLM ℝ v ψ) := by
  simp only [distributionPair, Distribution.lineDerivCLM_apply, test_line_postcomp]
  ring

theorem distributionPair_ofFun [MeasurableSpace E] [OpensMeasurableSpace E]
    {ν : Measure E} {F : E → ℂ} (hF : LocallyIntegrableOn F Ω ν) (ψ : 𝓓(Ω, ℂ)) :
    distributionPair (Distribution.ofFun Ω F ν ⊤) ψ = ∫ x in Ω, F x * ψ x ∂ν := by
  let r := TestFunction.postcompCLM Complex.reCLM ψ
  let i := TestFunction.postcompCLM Complex.imCLM ψ
  have off : ∀ x ∉ Ω, F x * ψ x = 0 := fun x hx => by simp [ψ.zero_on_compl hx]
  rw [distributionPair, Distribution.ofFun_apply hF, Distribution.ofFun_apply hF,
    ← integral_const_mul, ← integral_add (r.integrable_smul hF)
      ((i.integrable_smul hF).const_mul Complex.I),
    setIntegral_eq_integral_of_ae_compl_eq_zero (.of_forall off)]
  refine integral_congr_ae <| ae_of_all _ fun x => ?_
  change (ψ x).re • F x + Complex.I * ((ψ x).im • F x) = F x * ψ x
  rw [Complex.real_smul, Complex.real_smul, ← mul_assoc, ← add_mul, mul_comm Complex.I,
    Complex.re_add_im, mul_comm]

end ComplexTests

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : Opens (ι → ℂ)}
  {ν : Measure (ι → ℂ)} {U : Set (ι → ℂ)} {F : (ι → ℂ) → ℂ} {G : (ι → ℂ) → ι → ℂ}

/-- The coefficient of d z̄ⱼ in ∂̄T, defined by real distributional derivatives. -/
def distributionDbar (j : ι) (T : 𝓓'(Ω, ℂ)) : 𝓓'(Ω, ℂ) :=
  (2 : ℂ)⁻¹ • (Distribution.lineDerivCLM (X j) T +
    Complex.I • Distribution.lineDerivCLM (Y j) T)

theorem distributionPair_dbar (j : ι) (T : 𝓓'(Ω, ℂ)) (ψ : 𝓓(Ω, ℂ)) :
    distributionPair (distributionDbar j T) ψ =
      -((distributionPair T (TestFunction.lineDerivCLM ℝ (X j) ψ) +
        Complex.I * distributionPair T (TestFunction.lineDerivCLM ℝ (Y j) ψ)) / 2) := by
  rw [distributionDbar, distributionPair_smul, distributionPair_add, distributionPair_smul,
    distributionPair_line, distributionPair_line]
  ring

theorem distributionPair_dbar_ofFun (hF : LocallyIntegrableOn F Ω ν)
    (j : ι) (ψ : 𝓓(Ω, ℂ)) :
    distributionPair (distributionDbar j (Distribution.ofFun Ω F ν ⊤)) ψ =
      -(∫ x in Ω, F x * dbar (X j) (Y j) ψ x ∂ν) := by
  have integrable (φ : 𝓓(Ω, ℂ)) : Integrable (fun x => F x * φ x) (ν.restrict Ω) :=
    integrableOn_mul_test hF φ.continuous φ.hasCompactSupport φ.tsupport_subset
  rw [distributionPair_dbar, distributionPair_ofFun hF, distributionPair_ofFun hF,
    ← integral_const_mul, ← integral_add (integrable _) ((integrable _).const_mul Complex.I),
    ← integral_div]
  congr 1
  refine integral_congr_ae <| ae_of_all _ fun x => ?_
  simp only [dbar, test_line_apply]
  ring

/-- Component identities for a closed (0,1)-form. Local integrability is supplied
separately, since mathlib sets `ofFun` to zero outside its natural domain. -/
def DistributionClosed (ν : Measure (ι → ℂ)) (Ω : Opens (ι → ℂ))
    (G : (ι → ℂ) → ι → ℂ) : Prop :=
  ∀ j k, distributionDbar k (Distribution.ofFun Ω (fun y => G y j) ν ⊤) =
    distributionDbar j (Distribution.ofFun Ω (fun y => G y k) ν ⊤)

/-- Component identities for ∂̄F = G, with local integrability supplied separately. -/
def DistributionDbarEq (ν : Measure (ι → ℂ)) (Ω : Opens (ι → ℂ))
    (F : (ι → ℂ) → ℂ) (G : (ι → ℂ) → ι → ℂ) : Prop :=
  ∀ j, distributionDbar j (Distribution.ofFun Ω F ν ⊤) =
    Distribution.ofFun Ω (fun y => G y j) ν ⊤

theorem dbarClosed_iff_distribution (op : IsOpen U)
    (hG : ∀ j, LocallyIntegrableOn (fun y => G y j) U ν) :
    DbarClosed ν U G ↔ DistributionClosed ν ⟨U, op⟩ G := by
  let Ω : Opens (ι → ℂ) := ⟨U, op⟩
  have hp (j k : ι) := distributionPair_dbar_ofFun (Ω := Ω) (hG j) k
  constructor
  · intro h j k
    apply distribution_eq_iff_pair.mpr
    intro ψ
    rw [hp j k, hp k j]
    exact congrArg Neg.neg (h j k ψ ψ.contDiff ψ.hasCompactSupport ψ.tsupport_subset)
  · intro h j k ψ smooth compact sub
    let φ : 𝓓(Ω, ℂ) := ⟨ψ, smooth, compact, sub⟩
    have e := distribution_eq_iff_pair.mp (h j k) φ
    rw [hp j k, hp k j] at e
    exact neg_injective e

theorem hasWeakDbar_iff_distribution (op : IsOpen U) :
    HasWeakDbar ν U F G ↔ LocallyIntegrableOn F U ν ∧
      (∀ j, LocallyIntegrableOn (fun y => G y j) U ν) ∧ DistributionDbarEq ν ⟨U, op⟩ F G := by
  let Ω : Opens (ι → ℂ) := ⟨U, op⟩
  constructor
  · rintro ⟨hF, hG, h⟩
    refine ⟨hF, hG, fun j => distribution_eq_iff_pair.mpr fun ψ => ?_⟩
    rw [distributionPair_dbar_ofFun (Ω := Ω) hF, distributionPair_ofFun (Ω := Ω) (hG j)]
    exact (h j ψ ψ.contDiff ψ.hasCompactSupport ψ.tsupport_subset).symm
  · rintro ⟨hF, hG, h⟩
    refine ⟨hF, hG, fun j ψ smooth compact sub => ?_⟩
    let φ : 𝓓(Ω, ℂ) := ⟨ψ, smooth, compact, sub⟩
    have e := distribution_eq_iff_pair.mp (h j) φ
    rw [distributionPair_dbar_ofFun (Ω := Ω) hF, distributionPair_ofFun (Ω := Ω) (hG j)] at e
    exact e.symm

end Kahler
