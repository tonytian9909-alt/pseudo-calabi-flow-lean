module

public import Kahler.WeakDirectional
import Kahler.Mollify
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Testing a weak directional derivative against compactly supported C¹ functions

The smoothing radius keeps every test in a fixed compact subset of the open
set. Local integrability suffices to pass to the limit in both pairings.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Set Metric Filter
open scoped ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A single smoothing controls values and differentials uniformly.
The size of the enlargement of the support is prescribed independently. -/
theorem approximate_fderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {ψ : E → F} (reg : ContDiff ℝ 1 ψ) (c : HasCompactSupport ψ)
    {r ε : ℝ} (hr : 0 < r) (he : 0 < ε) :
    ∃ φ : E → F, ContDiff ℝ ∞ φ ∧ tsupport φ ⊆ cthickening r (tsupport ψ) ∧
      ∀ x, dist (φ x) (ψ x) ≤ ε ∧ dist (fderiv ℝ φ x) (fderiv ℝ ψ x) ≤ ε := by
  borelize E
  obtain ⟨p,hp,val⟩ := Mollify.close (.addHaar) reg.continuous c he
  obtain ⟨q,hq,der⟩ := Mollify.close (.addHaar) (reg.continuous_fderiv one_ne_zero) (c.fderiv ℝ) he
  have hd := lt_min hr (lt_min hp hq)
  let b : ContDiffBump (0 : E) := ⟨_,_,half_pos hd,half_lt_self hd⟩
  refine ⟨Mollify.smooth (.addHaar) b ψ, b.hasCompactSupport_normed.contDiff_convolution_left _
    b.contDiff_normed reg.continuous.locallyIntegrable,
    (Mollify.support _ b).trans (cthickening_mono (min_le_left _ _) _), fun x => ?_⟩
  rw [Mollify.fderiv_smooth _ _ reg c]
  exact ⟨val b ((min_le_right _ _).trans (min_le_left _ _)) x,
    der b ((min_le_right _ _).trans (min_le_right _ _)) x⟩

private theorem tendsto_pair {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] {ν : Measure X} {U K : Set X} {f : X → ℝ}
    (compact : IsCompact K) (sub : K ⊆ U)
    (hf : LocallyIntegrableOn f U ν) {ψ : X → ℝ} {φ : ℕ → X → ℝ}
    (reg : Continuous ψ) (supp : tsupport ψ ⊆ K) (sm : ∀ n, Continuous (φ n))
    (hs : ∀ n, tsupport (φ n) ⊆ K)
    {ε : ℕ → ℝ} (lim : Tendsto ε atTop (𝓝 0)) (near : ∀ n x, dist (φ n x) (ψ x) ≤ ε n) :
    Tendsto (fun n => ∫ x in U, f x * φ n x ∂ν) atTop (𝓝 (∫ x in U, f x * ψ x ∂ν)) := by
  have eq (z : X → ℝ) (hz : tsupport z ⊆ K) :
      (∫ x in U, f x * z x ∂ν) = (∫ x in K, f x * z x ∂ν) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := ν.restrict U) (s := K)
      (f := fun x => f x * z x) (fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport (mt (@hz x) hx), mul_zero]),
      Measure.restrict_restrict_of_subset sub]
  simp_rw [eq ψ supp, fun n => eq (φ n) (hs n)]
  obtain ⟨C,bound⟩ := compact.exists_bound_of_continuousOn reg.continuousOn
  have int : Integrable f (ν.restrict K) := hf.integrableOn_compact_subset sub compact
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖ * (C + 1))
    (Eventually.of_forall fun n => int.aestronglyMeasurable.mul (sm n).aestronglyMeasurable) ?_
    (int.norm.mul_const _) ?_
  · filter_upwards [lim.eventually (gt_mem_nhds one_pos)] with n hn
    filter_upwards [ae_restrict_mem compact.measurableSet] with x hx
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply (norm_le_norm_add_norm_sub (ψ x) (φ n x)).trans
    rw [← dist_eq_norm,dist_comm]
    exact add_le_add (bound x hx) ((near n x).trans hn.le)
  · refine Eventually.of_forall fun x => Tendsto.const_mul _ ?_
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => near n x) lim

variable [MeasurableSpace E] [BorelSpace E] {ν : Measure E}
  {U : Set E} {f g : E → ℝ} {v : E}

/-- Compactly supported C¹ tests are admissible for locally integrable
functions and their locally integrable weak directional derivatives. -/
theorem HasWeakDirectionalOn.test_of_locallyIntegrableOn
    (h : HasWeakDirectionalOn ν U f g v) (op : IsOpen U)
    (hf : LocallyIntegrableOn f U ν) (hg : LocallyIntegrableOn g U ν)
    {ψ : E → ℝ} (reg : ContDiff ℝ 1 ψ) (c : HasCompactSupport ψ) (sub : tsupport ψ ⊆ U) :
    (∫ y in U, g y * ψ y ∂ν) = -(∫ y in U, f y * fderiv ℝ ψ y v ∂ν) := by
  obtain ⟨r,hr,inside⟩ := c.isCompact.exists_cthickening_subset_open op sub
  have compact : IsCompact (cthickening r (tsupport ψ)) := c.isCompact.cthickening
  obtain ⟨ε,_,pos,lim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose φ sm supp near using fun n => approximate_fderiv reg c hr (pos n)
  have val := tendsto_pair compact inside hg reg.continuous (self_subset_cthickening _)
    (fun n => (sm n).continuous) supp lim (fun n x => (near n x).1)
  let A := ContinuousLinearMap.apply ℝ ℝ v
  have zero : Tendsto (fun n => ‖A‖ * ε n) atTop (𝓝 0) := by simpa using lim.const_mul ‖A‖
  have der := tendsto_pair compact inside hf
    ((reg.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := v)))
    ((tsupport_fderiv_apply_subset ℝ v).trans (self_subset_cthickening _))
    (fun n => ((sm n).continuous_fderiv (by simp)).clm_apply (continuous_const (y := v)))
    (fun n => (tsupport_fderiv_apply_subset ℝ v).trans (supp n)) zero
    (fun n x => (A.dist_le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_left (near n x).2 (norm_nonneg _)))
  exact tendsto_nhds_unique_of_eventuallyEq val der.neg (Eventually.of_forall fun n =>
    h (φ n) (sm n) (compact.of_isClosed_subset (isClosed_tsupport _) (supp n))
      ((supp n).trans inside))

variable [IsLocallyFiniteMeasure ν]

theorem HasWeakDirectionalOn.test (h : HasWeakDirectionalOn ν U f g v) (op : IsOpen U)
    (hf : MemLp f 2 (ν.restrict U)) (hg : MemLp g 2 (ν.restrict U))
    {ψ : E → ℝ} (reg : ContDiff ℝ 1 ψ) (c : HasCompactSupport ψ) (sub : tsupport ψ ⊆ U) :
    (∫ y in U, g y * ψ y ∂ν) = -(∫ y in U, f y * fderiv ℝ ψ y v ∂ν) :=
  h.test_of_locallyIntegrableOn op
    (locallyIntegrableOn_of_locallyIntegrable_restrict (hf.locallyIntegrable (by simp)))
    (locallyIntegrableOn_of_locallyIntegrable_restrict (hg.locallyIntegrable (by simp))) reg c sub

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem contDiff_of_tsupport_subset {n : WithTop ℕ∞} {ψ : E → ℝ} (op : IsOpen U)
    (reg : ContDiffOn ℝ n ψ U) (sub : tsupport ψ ⊆ U) : ContDiff ℝ n ψ := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hx : x ∈ U
  · exact reg.contDiffAt (op.mem_nhds hx)
  · exact contDiff_const.contDiffAt.congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp (mt (@sub x) hx))

theorem HasWeakDirectionalOn.test_on (h : HasWeakDirectionalOn ν U f g v) (op : IsOpen U)
    (hf : MemLp f 2 (ν.restrict U)) (hg : MemLp g 2 (ν.restrict U))
    {ψ : E → ℝ} (reg : ContDiffOn ℝ 1 ψ U) (c : HasCompactSupport ψ) (sub : tsupport ψ ⊆ U) :
    (∫ y in U, g y * ψ y ∂ν) = -(∫ y in U, f y * fderiv ℝ ψ y v ∂ν) := by
  exact h.test op hf hg (contDiff_of_tsupport_subset op reg sub) c sub

end Kahler
