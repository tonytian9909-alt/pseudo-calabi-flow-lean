module

public import Kahler.PerturbedVolume
public import Kahler.FormScalar
public import Kahler.Energy.MabuchiSegment

/-! # The unnormalized K-energy in different potential units

For d > 0 use ddᶜ = i∂∂̄/d. This divides both the Hessian of the
potential and the Ricci form by d. Replacing a reference potential f by
df leaves the metric fixed. Along an affine segment the extra factor d
in the speed cancels the reciprocal factor in the scalar curvature.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover
open MeasureTheory Set

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι]

namespace Form
variable [TopologicalSpace M] {a : ComplexCover ι κ M} (G : a.Form)

/-- Pointwise curvature for the perturbation in the unscaled convention. -/
def scalarAt (f : M → ℝ) := a.scalarOf (a.testForm G.coeff f)

variable [MeasurableSpace M]

def scalarAverage (f : M → ℝ) :=
  (∫ x, G.scalarAt f x ∂G.perturbedVolume f) / (G.perturbedVolume f).real univ

/-- Integral of minus the scalar curvature deviation paired with
the constant velocity of the affine path. Volumes are full powers. -/
def segmentEnergy (d : ℝ) (F H : M → ℝ) : ℝ :=
  ∫ t in (0:ℝ)..1,
    let φ := d⁻¹ • ((1 - t) • F + t • H)
    ∫ x, (H - F) x * (G.scalarAverage (d⁻¹ • F) / d - G.scalarAt φ x / d)
      ∂G.perturbedVolume φ

theorem segmentEnergy_rescale {d : ℝ} (hd : d ≠ 0) (f g : M → ℝ) :
    G.segmentEnergy d (d • f) (d • g) = G.segmentEnergy 1 f g := by
  refine intervalIntegral.integral_congr fun t _ => ?_
  have eq : d⁻¹ • ((1 - t) • (d • f) + t • (d • g)) = (1 - t) • f + t • g := by
    rw [smul_comm (1 - t) d, smul_comm t d, ← smul_add, inv_smul_smul₀ hd]
  dsimp only
  rw [eq, inv_smul_smul₀ hd, inv_one, one_smul, one_smul, ← smul_sub]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [Pi.smul_apply, smul_eq_mul, div_one, ← sub_div]
  rw [mul_comm d, mul_assoc, mul_div_cancel₀ _ hd]

end Form

variable [MetricSpace M] [Fintype κ] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [Nonempty M] {a : ComplexCover ι κ M}
  {b u v : a.Potential} {f g : M → ℝ}
  (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

namespace Potential.Represents

theorem scalarAverage_eq (p : b.Represents u f) :
    (Form.metric b).scalarAverage f = u.meanScalar ν := by
  have eq : (Form.metric b).scalarAt f = u.scalarCurvature := funext p.scalarOf_testForm
  rw [Form.scalarAverage, eq, p.perturbedVolume_eq, u.integral_topPower,
    ← u.probability_eq_riemannian ν]
  exact mul_div_cancel_left₀ _ u.topMass_pos.ne'

/-- Two independent endpoints in a fixed class. The entire factor is
the mass of the original top power, independent of t and the endpoints. -/
theorem segmentEnergy_eq (p : b.Represents u f) (q : b.Represents v g) :
    (Form.metric b).segmentEnergy 1 f g = b.topMass * u.mabuchi ν v (g - f) := by
  rw [(p.diff q).mabuchi_segment_integral ν, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr ?_
  rw [uIcc_of_le zero_le_one]
  intro t ht
  have h := p.between q ht
  have eq : (Form.metric b).scalarAt ((1 - t) • f + t • g) =
      (u.segment v t).scalarCurvature := funext h.scalarOf_testForm
  dsimp only
  simp only [inv_one, one_smul, div_one, p.scalarAverage_eq ν, eq, h.perturbedVolume_eq]
  rw [(u.segment v t).integral_topPower, h.topMass_eq, (u.segment v t).probability_eq_riemannian ν]

theorem segmentEnergy_scaled (p : b.Represents u f) (q : b.Represents v g) {d : ℝ}
    (hd : d ≠ 0) :
    (Form.metric b).segmentEnergy d (d • f) (d • g) =
      b.topMass * u.mabuchi ν v (g - f) :=
  ((Form.metric b).segmentEnergy_rescale hd f g).trans (p.segmentEnergy_eq ν q)

end Potential.Represents
end Kahler.ComplexCover
