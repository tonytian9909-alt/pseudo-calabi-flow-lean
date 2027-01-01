module

public import Kahler.WeakDirectionalTest
public import Kahler.WeakDifferential
import Mathlib.Tactic.Ring

/-! # Testing a weak differential against a local flux

Components of the flux are C¹ only inside the domain. The fixed
cutoff has compact support there. The estimate on the pairing uses
only the L² norms of the components, never their derivatives.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [IsLocallyFiniteMeasure ν]
  {U : Set E} {f g χ V : E → ℝ} {v : E}

/-- Integration by parts with an uncut C¹ factor. The integrability
of the divergence term follows from the compactly supported product. -/
theorem HasWeakDirectionalOn.cutoff (h : HasWeakDirectionalOn ν U f g v) (op : IsOpen U)
    (hf : MemLp f 2 (ν.restrict U)) (hg : MemLp g 2 (ν.restrict U))
    (sm : ContDiff ℝ 1 χ) (c : HasCompactSupport χ) (sub : tsupport χ ⊆ U)
    (reg : ContDiffOn ℝ 1 V U) (m : MemLp V 2 (ν.restrict U)) :
    IntegrableOn (fun x => f x * χ x * fderiv ℝ V x v) U ν ∧
      (∫ x in U, f x * χ x * fderiv ℝ V x v ∂ν) =
        -(∫ x in U, (g x * χ x + f x * fderiv ℝ χ x v) * V x ∂ν) := by
  have inc : tsupport (χ * V) ⊆ U := tsupport_mul_subset_left.trans sub
  have test : ContDiff ℝ 1 (χ * V) := contDiff_of_tsupport_subset op (sm.contDiffOn.mul reg) inc
  have eq := h.test op hf hg test c.mul_right inc
  have dc : MemLp (fun x => fderiv ℝ χ x v) ⊤ (ν.restrict U) :=
    ((sm.continuous_fderiv one_ne_zero).clm_apply continuous_const).memLp_of_hasCompactSupport
      (c.fderiv_apply ℝ v)
  have dp : MemLp (fun x => fderiv ℝ (χ * V) x v) 2 (ν.restrict U) :=
    ((test.continuous_fderiv one_ne_zero).clm_apply continuous_const).memLp_of_hasCompactSupport
      (c.mul_right.fderiv_apply ℝ v)
  have ip : Integrable (fun x => f x * fderiv ℝ (χ * V) x v) (ν.restrict U) :=
    hf.integrable_mul dp
  have idc : Integrable (fun x => f x * fderiv ℝ χ x v * V x) (ν.restrict U) :=
    (hf.fun_mul dc (r := 2)).integrable_mul m
  have ig : Integrable (fun x => g x * (χ * V) x) (ν.restrict U) :=
    hg.integrable_mul (test.continuous.memLp_of_hasCompactSupport (p := 2) c.mul_right)
  have d : (fun x => f x * χ x * fderiv ℝ V x v) =ᵐ[ν.restrict U]
      fun x => f x * fderiv ℝ (χ * V) x v - f x * fderiv ℝ χ x v * V x := by
    filter_upwards [ae_restrict_mem op.measurableSet] with x hx
    rw [fderiv_mul (sm.differentiable one_ne_zero x)
      ((reg.contDiffAt (op.mem_nhds hx)).differentiableAt one_ne_zero)]
    change _ = f x * (χ x * fderiv ℝ V x v + V x * fderiv ℝ χ x v) - _
    ring
  refine ⟨(ip.sub idc).congr d.symm,?_⟩
  rw [integral_congr_ae d,integral_sub ip idc,← neg_eq_iff_eq_neg.mpr eq,
    show ∀ a b : ℝ, -a - b = -(a + b) by intros; ring,← integral_add ig idc]
  apply congrArg Neg.neg
  exact integral_congr_ae (ae_of_all _ fun x => by simp only [Pi.mul_apply]; ring)

/-- A finite collection of fluxes with one parameter-dependent size `N`.
The constants control each component uniformly in that parameter. -/
theorem InW12On.div_bound {J Z : Type*} [Fintype J]
    (h : InW12On ν U f) (op : IsOpen U)
    (sm : ContDiff ℝ 1 χ) (c : HasCompactSupport χ) (sub : tsupport χ ⊆ U)
    (v : J → E) (F : Z → J → E → ℝ) (N : Z → ℝ)
    (reg : ∀ z k, ContDiffOn ℝ 1 (F z k) U)
    (bounds : ∀ k, ∃ A : ℝ, 0 ≤ A ∧ ∀ z,
      ∃ m : MemLp (F z k) 2 (ν.restrict U), ‖m.toLp _‖ ≤ A * N z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, |∫ x in U, f x * χ x *
      (∑ k, fderiv ℝ (F z k) x (v k)) ∂ν| ≤ C * N z := by
  obtain ⟨hf,G,mG,weak⟩ := h
  choose A hA cap using bounds
  have mg (k) : MemLp (fun x => G x (v k)) 2 (ν.restrict U) :=
    (ContinuousLinearMap.apply ℝ ℝ (v k)).comp_memLp' mG
  let d (k : J) (x : E) := G x (v k) * χ x + f x * fderiv ℝ χ x (v k)
  have md (k) : MemLp (d k) 2 (ν.restrict U) := by
    have dχ : MemLp (fun x => fderiv ℝ χ x (v k)) ⊤ (ν.restrict U) :=
      ((sm.continuous_fderiv one_ne_zero).clm_apply continuous_const).memLp_of_hasCompactSupport
        (c.fderiv_apply ℝ (v k))
    exact ((mg k).fun_mul (sm.continuous.memLp_of_hasCompactSupport (p := ⊤) c)
      (r := 2)).add (hf.fun_mul dχ)
  refine ⟨∑ k, ‖(md k).toLp _‖ * A k, Finset.sum_nonneg fun k _ =>
    mul_nonneg (norm_nonneg _) (hA k),fun z => ?_⟩
  choose m hm using fun k => cap k z
  have parts (k) := (weak (v k)).cutoff op hf (mg k) sm c sub (reg z k) (m k)
  simp only [Finset.mul_sum]
  rw [integral_finsetSum _ (fun k _ => (parts k).1), Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  have pair : (∫ x in U, d k x * F z k x ∂ν) =
      ⟪(md k).toLp _,(m k).toLp _⟫ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(md k).coeFn_toLp,(m k).coeFn_toLp] with x hx hy
    rw [Real.inner_apply, hx, hy, mul_comm]
  rw [(parts k).2, abs_neg, mul_assoc]
  change |∫ x in U, d k x * F z k x ∂ν| ≤ _
  rw [pair]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hm k) (norm_nonneg _))

end Kahler
