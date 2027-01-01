module

public import Kahler.RicciWedge
public import Kahler.Energy.CoverMabuchiCocycle
import Kahler.CoverPartition

/-! # K-energy based at a fixed Kähler form

Use the first variation of Berman–Berndtsson (3.1) on the segment
from zero. The cocycle formula identifies a difference of values
with a single relative energy. No convexity along affine paths is used.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover
open MeasureTheory Set

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace M]

namespace Form
variable [TopologicalSpace M] {a : ComplexCover ι κ M} (G : a.Form)

/-- Mean scalar curvature with the same convention for Ricci as for the potential. -/
def wedgeAverage (d : ℝ) (f : M → ℝ) : ℝ :=
  (∫ x, G.wedgeScalar d f x ∂G.perturbedVolume f) / (G.perturbedVolume f).real univ

/-- The unnormalized Mabuchi functional, fixed to vanish at the origin. -/
def wedgeEnergy (d : ℝ) (F : M → ℝ) : ℝ :=
  ∫ t in (0:ℝ)..1,
    let φ := d⁻¹ • (t • F)
    ∫ x, F x * (G.wedgeAverage d 0 - G.wedgeScalar d φ x) ∂G.perturbedVolume φ

end Form

namespace Potential.Represents
variable [MetricSpace M] {a : ComplexCover ι κ M}
  {b u v : a.Potential} {f g : M → ℝ} {d : ℝ}

theorem wedgeAverage_eq (p : b.Represents u f) (d : ℝ) :
    (Form.metric b).wedgeAverage d f = (Form.metric b).scalarAverage f / d := by
  simp_rw [Form.wedgeAverage, p.wedgeScalar_eq, integral_div, Form.scalarAverage]
  rw [div_right_comm]

/-- The only comparison of paths here concerns their evaluation on [0,1]. -/
theorem wedgeEnergy_eq (p : b.Represents u f) (hd : d ≠ 0) :
    (Form.metric b).wedgeEnergy d (d • f) =
      (Form.metric b).segmentEnergy d 0 (d • f) := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro t ht
  have h : d⁻¹ • (t • (d • f)) = t • f := by rw [smul_comm t d, inv_smul_smul₀ hd]
  simp only [smul_zero, zero_add, h, sub_zero, b.represents_self.wedgeAverage_eq,
    (p.segment ht).wedgeScalar_eq]

variable [Fintype κ] [CompactSpace M] [BorelSpace M] [Nonempty M]
  (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

include ν in
theorem wedgeAverage_invariant (p : b.Represents u f) (hb : b.RegularLogVolume) (d : ℝ) :
    (Form.metric b).wedgeAverage d f = (Form.metric b).wedgeAverage d 0 := by
  rw [p.wedgeAverage_eq, b.represents_self.wedgeAverage_eq, p.scalarAverage_eq ν,
    b.represents_self.scalarAverage_eq ν, p.meanScalar_eq a.cutoffs ν hb]

theorem wedgeEnergy_scaled (p : b.Represents u f) (hd : d ≠ 0) :
    (Form.metric b).wedgeEnergy d (d • f) = b.topMass * b.mabuchi ν u f := by
  have eq := b.represents_self.segmentEnergy_scaled ν p hd
  rw [smul_zero, sub_zero] at eq
  exact (p.wedgeEnergy_eq hd).trans eq

theorem wedgeEnergy_sub (p : b.Represents u f) (q : b.Represents v g)
    (hb : b.RegularLogVolume) (hd : d ≠ 0) :
    (Form.metric b).wedgeEnergy d (d • g) - (Form.metric b).wedgeEnergy d (d • f) =
      b.topMass * u.mabuchi ν v (g - f) := by
  rw [p.wedgeEnergy_scaled ν hd, q.wedgeEnergy_scaled ν hd, ← mul_sub,
    p.mabuchi_cocycle a.cutoffs ν q hb]

end Potential.Represents
end Kahler.ComplexCover
