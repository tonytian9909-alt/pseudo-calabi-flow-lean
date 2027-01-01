module

public import Kahler.SwapAtlas
public import Kahler.AtlasScalar

/-! # Restricting an atlas to its normal metric

For a reference integral use the same normal directions and the
reference potential in both entries. The cutoff and the scalar laws
are inherited, independently of the chosen representative of the volume.
-/
@[expose] public section
noncomputable section
namespace Kahler
open MeasureTheory RealFlux

variable {M E V ι κ : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [Fintype ι] [DecidableEq ι]
  {μ μ₀ : Measure M} {ν : Measure V} {s : M → NormalPair ι E} {χ : M → ℝ}

namespace NormalPair

/-- The background slice uses the reference potential for both entries,
leaving the point and all coordinate directions unchanged. -/
def reference (z : NormalPair ι E) : NormalPair ι E :=
  { z with
    u := z.b
    real := z.baseReal
    smooth := z.baseSmooth
    a := fun _ => 1
    pos := fun _ => zero_lt_one
    diag := by simp [z.base, MatrixCalculus.weights] }

end NormalPair

namespace PotentialChart
open PotentialAtlas

def reference (c : PotentialChart μ ν s χ) (h : Continuous fun x => (s x).reverseLogAt)
    (hv : μ₀ = otherVolume μ s) :
    PotentialChart μ₀ ν (fun x => (s x).reference) χ where
  U := c.U
  isOpen := c.isOpen
  region := c.region
  param := c.param
  cont := c.cont
  X := c.X
  Y := c.Y
  moving := c.base
  base := c.base
  smooth := c.baseSmooth
  baseSmooth := c.baseSmooth
  change y hy := let m := c.change y hy
    ⟨m.A, m.unit, m.background, m.background⟩
  volume := by rw [hv]; exact c.other_volume h
  outside := c.outside
  cutoff := c.cutoff
  compact := c.compact
  interior := c.interior

end PotentialChart

namespace PotentialAtlas
variable [Fintype κ] (a : PotentialAtlas κ μ ν s) (h : a.HasSections)
  (hv : μ₀ = otherVolume μ s) {q : M → E → M}

def reference : PotentialAtlas κ μ₀ ν (fun x => (s x).reference) where
  χ := a.χ
  chart i := (a.chart i).reference (a.continuous_reverseLog h) hv
  continuous := a.continuous
  one := a.one

theorem reference_param (i : κ) :
    ((a.reference h hv).chart i).param = (a.chart i).param := rfl

theorem reference_source (i : κ) :
    ((a.reference h hv).chart i).U = (a.chart i).U := rfl

theorem reference_cutoffs (cut : a.Cutoffs q) : (a.reference h hv).Cutoffs q :=
  ⟨cut.center, cut.cont, cut.diff, cut.support, cut.sections, cut.change⟩

theorem reference_scalar {f : M → ℝ} {F : M → E → ℂ}
    (hf : a.Scalar f F) : (a.reference h hv).Scalar f F :=
  ⟨hf.smooth, hf.change⟩

end PotentialAtlas
end Kahler
