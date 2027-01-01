module

public import Kahler.CoverProbability
public import Kahler.CoverLength
public import Kahler.Sobolev.UniformSobolev

/-! # Energy tests on positive potentials of a compact complex cover

The index is the metric potential. The existence of a global difference
places it in the background class. Changing the representative of that
difference has no effect on the gradient or the volume.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open MeasureTheory

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} (b : a.Potential) {u : a.Potential} {φ : M → ℝ}

abbrev SameClass := {v : a.Potential // ∃ f, b.Represents v f}

def origin : b.SameClass := ⟨b, 0, b.represents_self⟩

variable {b} in
def Represents.member (h : b.Represents u φ) : b.SameClass := ⟨u, φ, h⟩

variable [Fintype κ] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [Nonempty M]
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

/-- Only chartwise C¹ functions are tested. The Poincaré and Sobolev
inequalities on this family remain explicit external hypotheses. -/
def energyFamily (v : b.SameClass) : MovingSlice (b.probability ν) where
  F := b.ratio v.val
  continuous := b.continuous_ratio v.val
  normalized := v.property.elim fun _ h => h.normalized w ν
  domain := {f | ∀ i, ContDiffOn ℝ 1 (f ∘ a.e i) (a.e i).source}
  grad := v.val.length

theorem energy_volume (v : b.SameClass) :
    (b.energyFamily w ν v).volume = v.val.probability ν :=
  v.property.elim fun _ h => (h.probability_ratio w ν).symm

theorem origin_volume : (b.energyFamily w ν b.origin).volume = b.probability ν :=
  b.energy_volume w ν b.origin

theorem origin_log (x : M) : (b.energyFamily w ν b.origin).F x = 0 := by
  change b.ratio b x = 0
  rw [ratio, sub_self, Complex.zero_re]

end Kahler.ComplexCover.Potential
