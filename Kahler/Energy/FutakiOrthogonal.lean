module

public import Kahler.Energy.Futaki
public import Kahler.GradientActionChart

/-! # From a cscK metric to orthogonality of a Poisson solution

A test direction is the gradient for the anchor metric k. Compare
the two affine segments from k to the cscK metric and to the metric
in the Poisson equation. No compatibility of gauges along solutions
is needed, and all three volumes are normalized separately.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MeasureTheory Set

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} [Fintype κ] [MeasurableSpace M] [BorelSpace M]
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
  {k b g : a.Potential} {θ : a.Test4} {φ ψ : M → ℝ} {c : ℝ}

/-- Spatial identities for one fixed gradient in a changing class
representative. No vanishing of an integral is imposed on the velocity. -/
def GradientTransport (k : a.Potential) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
    (θ : a.Test4) (g : a.Potential) (φ : M → ℝ) : Prop :=
  ∃ δ : a.Test4, δ.val = k.gradientAction θ.val φ ∧
    ∀ t ∈ Icc (0 : ℝ) 1, (k.segment g t).LiePotential ν (k.gradientAction θ.val) (θ + t • δ)

variable [CompactSpace M] [Nonempty M]
include w

theorem LiePotential.poisson (z : a.Test4)
    (lie : g.LiePotential ν (k.gradientAction θ.val) z) (v : a.Test4)
    (eq : ∀ x, g.laplacian v.val x = c - g.scalarCurvature x) :
    k.integratedAction ν g θ.val v.val = g.futaki ν c z := by
  have zero (x : M) : k.gradientAction θ.val 0 x = 0 := by
    simpa using k.gradientAction_smul θ.val (0 : M → ℝ) 0 x
  have d := lie.divergence v.val 0 (Test4.twice v) (fun _ => contDiffOn_const) (-1)
  simp only [Pi.zero_apply, zero_sub, neg_neg, one_mul, mul_one, zero, zero_add] at d
  have hv := Test4.twice v
  have hz := Test4.twice z
  have int {f : M → ℝ} (h : Continuous f) : Integrable f (g.probability ν) :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  erw [integral_add (int (k.continuous_gradientAction (Test4.twice θ) hv))
    (int ((a.continuous_test hv).mul (g.continuous_laplacian hz)))] at d
  have e : k.integratedAction ν g θ.val v.val = g.pairing ν v.val z.val :=
    eq_neg_of_add_eq_zero_left d
  rw [e, g.pairing_comm w ν hv hz, pairing, ← integral_neg, futaki]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [eq, ← mul_neg, neg_sub]

theorem integratedAction_zero_of_cscK (hk : k.Smooth) (hb : b.Smooth) (hg : g.Smooth)
    (rb : k.Represents b ψ) (rg : k.Represents g φ)
    (base : k.GradientTransport ν θ b ψ) (target : k.GradientTransport ν θ g φ)
    (csc : ∀ x, b.scalarCurvature x = c) (v : a.Test4)
    (eq : ∀ x, g.laplacian v.val x = c - g.scalarCurvature x) :
    k.integratedAction ν g θ.val v.val = 0 := by
  obtain ⟨p,hp,lp⟩ := base
  obtain ⟨q,hq,lq⟩ := target
  have last := lq 1 ⟨zero_le_one, le_rfl⟩
  rw [segment_one, one_smul] at last
  rw [LiePotential.poisson w ν _ last v eq, rg.futaki_eq w ν hk hg θ q hq lq,
    ← rb.futaki_eq w ν hk hb θ p hp lp]
  simp only [futaki, csc, sub_self, mul_zero, integral_zero]

end Kahler.ComplexCover.Potential
