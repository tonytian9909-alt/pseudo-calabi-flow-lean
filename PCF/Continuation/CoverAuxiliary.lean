module

public import PCF.Equation.Charts.CoverSpaces
public import PCF.Continuation.PotentialEstimate
public import LCMA.Inverse
public import LCMA.SmoothFamily
public import Kahler.PoissonGauge
import LCMA.PoissonSmoothing
import Kahler.Energy.CoverAubinCocycleSegment
import Kahler.CoverShift
import Mathlib.Tactic.NormNum

/-! # Using one projected Laplacian for the LCMA comparison

The implicit metric is fixed by an affine Monge–Ampère problem.
On each affine segment return to the normalized family before applying
the projected Laplacian from the Chen–Zheng chart. No regularity of the
inverse with respect to the segment parameter is used.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow.CoverModel
open Kahler MeasureTheory Set

variable {H X κ E F Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ν : Measure (Fin n → ℂ)} [haar : ν.IsAddHaarMeasure]
  {P : PCF.ParabolicTheory.Poisson E Y} {ι : E →L[ℝ] F} {log : E → F}
  {c : CoverModel H a ν (P.evolution ι log)}

/-- Application of Yau, §6, Lemma 2, to the actual smooth potentials.
Every smooth Kähler potential must have a representative in the
chosen gauge. -/
def AuxiliaryData (c : CoverModel H a ν (P.evolution ι log)) : Prop :=
  c.family.b.AffineMA

theorem smooth_slice (c : CoverModel H a ν (P.evolution ι log)) (i : H) :
    (c.slice i).val.Smooth :=
  c.smoothGeometry.background.of_represents (c.family.represents i) (c.smoothGeometry.smooth i)

theorem AuxiliaryData.solve (y : c.AuxiliaryData) (h : H) : LCMA.ImplicitSolvableAt (c.slice h) :=
  .of_smooth c.smoothGeometry.background y (c.smooth_slice h)

theorem AuxiliaryData.smoothImplicit (y : c.AuxiliaryData) : LCMA.SmoothImplicit c.slice :=
  .of_smooth c.smoothGeometry.background y c.smooth_slice

namespace AuxiliaryData
variable [Nonempty X] (y : c.AuxiliaryData) (s : c.Spaces) (unit : ∀ x, c.ev x (ι P.one) = 1)
include s unit

theorem tests (h : H) : c.family.b.PoissonTests (c.family.u h) ν :=
  LCMA.slicePoisson_tests a.cutoffs ν (g := c.slice h) (s.projected unit h)

/-- Normalization gives the Poisson test property at any smooth member
of the class, independently of how that metric was constructed. -/
theorem tests_of_smooth {k : a.Potential} {φ : X → ℝ}
    (rep : c.family.b.Represents k φ) (smooth : k.Smooth) : c.family.b.PoissonTests k ν := by
  obtain ⟨j,d,ej⟩ := c.complete _ (rep.smoothScalar c.smoothGeometry.background smooth) ⟨_,rep⟩
  have hj := c.family.represents j
  rw [ej] at hj
  apply (tests s unit j).of_shift (c := d)
  simpa only [sub_self] using (rep.shift d).diff hj

theorem segment_tests {k u : a.Potential} {ψ φ : X → ℝ}
    (rk : c.family.b.Represents k ψ) (ru : c.family.b.Represents u φ)
    (sk : k.Smooth) (su : u.Smooth) :
    ∀ t ∈ Icc (0 : ℝ) 1, c.family.b.PoissonTests (k.segment u t) ν := by
  intro t ht
  exact tests_of_smooth s unit (rk.symm.diff ((rk.diff ru).segment ht)) (sk.segment su t)

theorem class_tests (g : LCMA.SmoothClass c.family.b) :
    c.family.b.PoissonTests g.val.val ν :=
  tests_of_smooth s unit g.val.property.choose_spec g.property

include y in
theorem poisson : LCMA.AuxiliaryPoisson c.slice ν :=
  .of_smooth c.smoothGeometry.background y (class_tests s unit) c.smooth_slice

end AuxiliaryData
end PCF.Flow.CoverModel
