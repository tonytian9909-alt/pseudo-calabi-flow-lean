module

public import Kahler.LineEnergy
public import Kahler.ProjectedLevel

/-! # Weighted vertical Hessian comparison

A weight on the base is needed only near the projection of the cutoff.
It can be a local Monge–Ampère density, even if its chosen extension
to the rest of the chart has no regularity.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Set ComplexHessian
open PotentialChart (complexify)
open scoped ContDiff

/-- A local coefficient can be arbitrary off the closed support. -/
theorem integrable_mul_of_tsupport {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} [IsLocallyFiniteMeasure μ]
    {f g : X → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
    (hg : ∀ x ∈ tsupport f, ContinuousAt g x) : Integrable (fun x => f x * g x) μ := by
  have h : Continuous (fun x => f x * g x) := continuous_of_tsupport fun x hx =>
    hf.continuousAt.mul (hg _ (tsupport_mul_subset_left hx))
  exact h.integrable_of_hasCompactSupport hc.mul_right

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y]
  [BorelSpace Y] {ν : Measure Y} [SFinite ν] [IsLocallyFiniteMeasure ν]
  {χ a : Y × ℂ → ℝ} {ρ : Y → ℝ} {m : ℕ}

/-- The factor m is exact, including at m = 1 where the energy is unweighted. -/
theorem weighted_fiber_bound (hm : 0 < m) (reg : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (nn : ∀ p, 0 ≤ χ p)
    (ca : ∀ p ∈ tsupport χ, ContinuousAt a p)
    (cr : ∀ y ∈ Prod.fst '' tsupport χ, ContinuousAt ρ y)
    (pr : ∀ y ∈ Prod.fst '' tsupport χ, 0 ≤ ρ y)
    (bd : ∀ p ∈ tsupport χ, -(dz 1 Complex.I
      (dbar 1 Complex.I (complexify fun z => χ (p.1,z))) p.2).re ≤ a p) :
    (m:ℝ) * (∫ y, complexFiberEnergy χ (m+1) y * ρ y ∂ν) ≤
      ∫ p, χ p ^ m * (a p * ρ p.1) ∂ν.prod volume := by
  obtain ⟨smooth,_,support,_⟩ := complexFiberEnergy_properties reg hc nn (m+1) zero_lt_one
  have ci : HasCompactSupport (complexFiberEnergy χ (m+1)) :=
    (hc.image continuous_fst).of_isClosed_subset (isClosed_tsupport _) support
  have hi := integrable_mul_of_tsupport (μ := ν) smooth.continuous ci
    (fun y hy => cr y (support hy))
  have sub : tsupport (fun p => χ p ^ m) ⊆ tsupport χ :=
    tsupport_comp_subset (g := fun t : ℝ => t ^ m) (zero_pow hm.ne') χ
  have comp := hc.of_isClosed_subset (isClosed_tsupport _) sub
  have right : Integrable (fun p => χ p ^ m * (a p * ρ p.1)) (ν.prod volume) :=
    integrable_mul_of_tsupport (reg.continuous.pow _) comp fun p hp =>
      (ca p (sub hp)).mul ((cr _ ⟨p,sub hp,rfl⟩).comp continuousAt_fst)
  rw [integral_prod _ right,← integral_const_mul]
  refine integral_mono_ae (hi.const_mul _) right.integral_prod_left ?_
  filter_upwards [right.prod_right_ae] with y iy
  let f (z : ℂ) := χ (y,z)
  have hf : ContDiff ℝ 2 f := (reg.of_le (by simp)).comp (contDiff_const.prodMk contDiff_id)
  have cp : HasCompactSupport f :=
    (hc.image continuous_snd).of_isClosed_subset (isClosed_tsupport f)
      (fun z hz => ⟨(y,z),tsupport_comp_subset_preimage (f := fun z : ℂ => (y,z)) χ
        (continuous_const.prodMk continuous_id) hz,rfl⟩)
  let l := dz 1 Complex.I (dbar 1 Complex.I (complexify f))
  have cl : Continuous l := continuous_iff_continuousAt.mpr fun _ =>
    (contDiff_dz _ _ (contDiff_dbar _ _ (contDiff_ofReal hf.contDiffAt)
      (m := 1) (by norm_num)) (m := 0) (by norm_num)).continuousAt
  have pow : HasCompactSupport (fun z => f z ^ m) :=
    cp.mono (fun z hz hx => hz (by simp only [show f z = 0 from hx,zero_pow hm.ne']))
  have il : Integrable (fun z => f z ^ m * (-(l z).re)) volume :=
    ((hf.continuous.pow m).mul (Complex.continuous_re.comp cl).neg).integrable_of_hasCompactSupport
      pow.mul_right
  change (m:ℝ) * (complexFiberEnergy χ (m+1) y * ρ y) ≤ _
  rw [← mul_assoc,complexFiberEnergy,show m+1-2 = m-1 by omega,line_energy hf cp m,
    ← integral_mul_const]
  refine integral_mono (il.mul_const _) iy fun z => ?_
  change f z ^ m * (-(l z).re) * ρ y ≤ f z ^ m * (a (y,z) * ρ y)
  by_cases hz : (y,z) ∈ tsupport χ
  · rw [mul_assoc]
    have le : -(l z).re ≤ a (y,z) := bd (y,z) hz
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right le (pr y ⟨(y,z),hz,rfl⟩))
      (pow_nonneg (nn (y,z)) m)
  have zero : χ (y,z) = 0 := image_eq_zero_of_notMem_tsupport hz
  unfold f
  rw [zero,zero_pow hm.ne',zero_mul,zero_mul,zero_mul]

end Kahler
