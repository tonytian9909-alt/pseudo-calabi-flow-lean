module

public import Kahler.Pluripotential.LocalContinuousWedgeProduct
import Kahler.LocalMeasureExt
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Positivity

/-! # The smooth density of a local Monge–Ampère measure

The constant sequence in the decreasing-test formulation identifies
all compactly supported smooth pairings. Local measure uniqueness then
identifies the measure itself, without any boundedness assumption on
the domain or on the density near its boundary.
-/
@[expose] public section
namespace Kahler.InverseCapacity
open ComplexCoordinates ComplexHessian LocalMixed MeasureTheory Metric Set Filter
open scoped ComplexOrder ContDiff Topology Matrix.Norms.Operator

variable {m : ℕ}
local notation "E" => (Fin m → ℂ)
variable {Ω : Set (Fin m → ℂ)} {f : (Fin m → ℂ) → ℝ} {μ : Measure Ω}

/-- A globally smooth representative suffices. Positivity of its
complex Hessian is only required on the open set. -/
theorem IsLocalMA.smooth_pairing (ma : IsLocalMA (Ω.domRestrict f) μ)
    (op : IsOpen Ω) (sm : ContDiff ℝ ∞ f) (p : ContinuousPSHOn Ω f)
    {b : E → ℝ} (reg : ContDiff ℝ ∞ b) (cp : HasCompactSupport b) (supp : tsupport b ⊆ Ω) :
    (∫ x : Ω, b x ∂μ) = ∫ x, b x * topWedgeDensity (form f x) := by
  obtain ⟨K,ck,near,sub⟩ := exists_compact_between cp op supp
  have cl := closure_minimal (interior_subset (s := K)) ck.isClosed
  have cv := ma.weak _ isOpen_interior (ck.of_isClosed_subset isClosed_closure cl)
    (cl.trans sub) (fun _ => f) (fun _ => sm) (fun _ => p.mono (interior_subset.trans sub))
    (fun _ hx => ⟨antitone_const,by
      rw [extension_of_mem (sub (interior_subset hx))]
      exact tendsto_const_nhds⟩) b reg near
  exact tendsto_nhds_unique cv tendsto_const_nhds

/-- The smooth density in full exterior-power units on the subtype. -/
theorem IsLocalMA.smooth_density (ma : IsLocalMA (Ω.domRestrict f) μ)
    (op : IsOpen Ω) (sm : ContDiff ℝ ∞ f) (p : ContinuousPSHOn Ω f) :
    μ = (volume.comap (Subtype.val : Ω → E)).withDensity
      (fun x => ENNReal.ofReal (topWedgeDensity (form f x.val))) := by
  let ρ := volume.comap (Subtype.val : Ω → E)
  have : IsLocallyFiniteMeasure ρ := by
    refine ⟨fun x => ⟨Subtype.val ⁻¹' ball x.val 1,
      continuous_subtypeVal.continuousAt (ball_mem_nhds _ zero_lt_one),?_⟩⟩
    unfold ρ
    rw [(MeasurableEmbedding.subtypeVal op.measurableSet).comap_apply]
    exact (measure_mono (image_preimage_subset _ _)).trans_lt measure_ball_lt_top
  let d (x : E) := topWedgeDensity (form f x)
  have pos (x : Ω) : (form f x.val).PosSemidef :=
    (continuousPSHOn_iff_gram op (sm.of_le (by simp)).contDiffOn).mp p x x.property
  have nn (x : Ω) : 0 ≤ d x.val := by
    rw [show d x.val = _ from topWedgeDensity_eq (pos x)]
    exact mul_nonneg (by positivity) (Complex.nonneg_iff.mp (pos x).det_nonneg).1
  have cd : Continuous (fun x : Ω => d x.val) := by
    have cf : Continuous (form f) := continuous_iff_continuousAt.mpr fun _ =>
      (contDiff_gram X Y (contDiff_ofReal sm.contDiffAt) (m := 0) (by simp)).continuousAt
    simp_rw [d,topWedgeDensity_eq (pos _)]
    exact continuous_const.mul (Complex.continuous_re.comp (cf.matrix_det.comp continuous_subtypeVal))
  let := ma.locallyFinite
  let := IsLocallyFiniteMeasure.withDensity_ofReal (μ := ρ) cd
  apply local_measure_ext op
  intro b reg cp supp
  rw [ma.smooth_pairing op sm p reg cp supp,
    integral_withDensity_eq_integral_toReal_smul cd.measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  calc
    _ = ∫ x in Ω, b x * d x := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      rw [image_eq_zero_of_notMem_tsupport (mt (@supp x) hx),zero_mul]
    _ = ∫ x : Ω, b x * d x ∂ρ :=
      (integral_subtype_comap op.measurableSet (fun x => b x * d x)).symm
    _ = _ := by
      apply integral_congr_ae
      exact ae_of_all _ fun x => by
        dsimp only
        rw [ENNReal.toReal_ofReal (nn x),smul_eq_mul,mul_comm]

end Kahler.InverseCapacity
