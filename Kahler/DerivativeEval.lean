module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Recovering a Banach derivative from separating evaluations

On a ball inside the domain we integrate the proposed derivative along
each segment. The fundamental theorem after evaluation identifies this
secant operator on the displacement. No uniform bound on the evaluations
or prior continuity of the original map is needed.
-/
@[expose] public section
namespace Kahler
open AffineMap MeasureTheory Filter Metric Set

variable {P F G X : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  (ev : X → F →L[ℝ] G) (sep : ∀ y z, (∀ x, ev x y = ev x z) → y = z)
  {f : P → F} {D : P → P →L[ℝ] F}

include sep

section
variable {U : Set P} (op : IsOpen U) (hd : ContinuousOn D U)
  (point : ∀ p ∈ U, ∀ x, HasFDerivAt (fun b => ev x (f b)) ((ev x).comp (D p)) p)
include op hd point

theorem hasStrictFDerivAt_of_eval_on {p : P} (hp : p ∈ U) : HasStrictFDerivAt f (D p) p := by
  rw [hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have near := op.mem_nhds hp
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (inter_mem near
    ((hd.continuousAt near).preimage_mem_nhds (ball_mem_nhds _ hε)))
  filter_upwards [continuousAt_fst.preimage_mem_nhds (ball_mem_nhds p hr),
    continuousAt_snd.preimage_mem_nhds (ball_mem_nhds p hr)] with q h₁ h₂
  let L (t : ℝ) := D (lineMap q.2 q.1 t)
  have seg (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) :
      lineMap q.2 q.1 t ∈ U ∧ L t ∈ ball (D p) ε := by
    rw [uIcc_of_le zero_le_one] at ht
    exact sub ((convex_ball p r).lineMap_mem h₂ h₁ ht)
  have c : ContinuousOn L (uIcc (0:ℝ) 1) :=
    hd.comp (lineMap q.2 q.1).differentiable.continuous.continuousOn (fun t ht => (seg t ht).1)
  let M := ∫ t in (0:ℝ)..1, L t
  have secant : f q.1 - f q.2 = M (q.1 - q.2) := by
    apply sep
    intro x
    let e := (ev x).comp (ContinuousLinearMap.apply ℝ F (q.1 - q.2))
    have der (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) :
        HasDerivAt (fun s : ℝ => ev x (f (lineMap q.2 q.1 s))) (e (L t)) t :=
      (point _ (seg t ht).1 x).comp_hasDerivAt t hasDerivAt_lineMap
    have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt der
      (e.continuous.comp_continuousOn c).intervalIntegrable
    rw [lineMap_apply_one, lineMap_apply_zero] at eq
    rw [map_sub]
    exact eq.symm.trans (e.intervalIntegral_comp_comm c.intervalIntegrable)
  have bound : ‖M - D p‖ ≤ ε := by
    have h (t : ℝ) (ht : t ∈ uIoc (0:ℝ) 1) : ‖L t - D p‖ ≤ ε := by
      rw [← dist_eq_norm]
      exact (mem_ball.mp (seg t (Ioc_subset_Icc_self ht)).2).le
    simpa only [M, intervalIntegral.integral_sub c.intervalIntegrable intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, one_smul, abs_one, mul_one] using
      intervalIntegral.norm_integral_le_of_norm_le_const h
  rw [secant]
  exact ((M - D p).le_opNorm _).trans (mul_le_mul_of_nonneg_right bound (norm_nonneg _))

theorem hasFDerivAt_of_eval_on {p : P} (hp : p ∈ U) : HasFDerivAt f (D p) p :=
  (hasStrictFDerivAt_of_eval_on ev sep op hd point hp).hasFDerivAt

end

variable (hd : Continuous D)
  (point : ∀ p x, HasFDerivAt (fun b => ev x (f b)) ((ev x).comp (D p)) p)
include hd point

theorem hasStrictFDerivAt_of_eval (p : P) : HasStrictFDerivAt f (D p) p :=
  hasStrictFDerivAt_of_eval_on ev sep isOpen_univ hd.continuousOn (fun b _ => point b) (mem_univ p)

theorem hasFDerivAt_of_eval (p : P) : HasFDerivAt f (D p) p :=
  hasFDerivAt_of_eval_on ev sep isOpen_univ hd.continuousOn (fun b _ => point b) (mem_univ p)

end Kahler
