module

public import Kahler.DomainPSH
public import Kahler.PolydiscDiameter
import Mathlib.Topology.Homeomorph.Lemmas

/-! # Dilation of plurisubharmonic weights and domains

An injective complex linear map carries a comparison disc to a disc
with the same parameter. In particular the dilation to unit diameter
preserves harmonic comparison without differentiating the weight.
-/

@[expose] public section
namespace Kahler
open scoped ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {U : Set E} {Φ : E → ℝ} {D : ℝ}

/-- Pullback along a complex linear embedding preserves continuous PSH. -/
theorem ContinuousPSHOn.comp_clm (p : ContinuousPSHOn U Φ) (L : F →L[ℂ] E)
    (inj : Function.Injective L) :
    ContinuousPSHOn (L ⁻¹' U) (Φ ∘ L) := by
  refine ⟨p.cont.comp L.continuous.continuousOn (fun _ hx => hx), ?_⟩
  intro x v hv r hr inside
  have ne : L v ≠ 0 := fun eq => hv (inj (eq.trans (map_zero L).symm))
  have disk (z : ℂ) : L (x + z • v) = L x + z • L v := by rw [map_add, map_smul]
  have mem (z) (hz : z ∈ Metric.closedBall (0 : ℂ) r) : L x + z • L v ∈ U := by
    rw [← disk]
    exact inside z hz
  simpa only [Function.comp_apply, disk] using p.compare (L x) (L v) ne r hr mem

theorem ContinuousPSHOn.dilate (p : ContinuousPSHOn U Φ) (hd : 0 < D) :
    ContinuousPSHOn {x | D • x ∈ U} (fun x => Φ (D • x)) :=
  p.comp_clm (D • ContinuousLinearMap.id ℂ E) (Homeomorph.smulOfNeZero D hd.ne' : E ≃ₜ E).injective

theorem PSHDomain.dilate (h : PSHDomain U) (hd : 0 < D) : PSHDomain {x | D • x ∈ U} := by
  let e : E ≃ₜ E := Homeomorph.smulOfNeZero D hd.ne'
  obtain ⟨ρ, smooth, psh, compact⟩ := h.exhaustion
  refine ⟨e.isOpen_preimage.mpr h.isOpen, e.isConnected_preimage.mpr h.isConnected,
    fun x => ρ (D • x), ?_, psh.dilate hd, fun c => e.isCompact_preimage.mpr (compact c)⟩
  exact smooth.comp (contDiffOn_id.const_smul D) (fun _ hx => hx)

/-- Dilation by the diameter bound gives Euclidean diameter at most one. -/
theorem dilate_diameter {ι : Type*} [Fintype ι] {U : Set (ι → ℂ)} (hd : 0 < D)
    (diam : ∀ x ∈ U, ∀ y ∈ U,
      dist (WithLp.toLp 2 x : EuclideanSpace ℂ ι) (WithLp.toLp 2 y) ≤ D) :
    ∀ x ∈ {x | D • x ∈ U}, ∀ y ∈ {y | D • y ∈ U},
      dist (WithLp.toLp 2 x : EuclideanSpace ℂ ι) (WithLp.toLp 2 y) ≤ 1 := by
  intro x hx y hy
  have bound := diam (D • x) hx (D • y) hy
  rw [WithLp.toLp_smul, WithLp.toLp_smul, dist_smul₀, Real.norm_of_nonneg hd.le] at bound
  exact (mul_le_mul_iff_right₀ hd).mp (bound.trans_eq (mul_one D).symm)

end Kahler
