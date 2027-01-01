module

public import Kahler.HolderSpaces.JetCoordinates
public import Kahler.HolderSpaces.LittleCompact
public import Kahler.HolderSpaces.JetCoverSmooth
public import Kahler.Energy.CoverMabuchi
public import Kahler.SmoothPotential
public import PCF.W1pEstimate.CoverFamily

/-! # Spatial coordinates before specifying a differential equation -/
@[expose] public section
noncomputable section
namespace PCF.Flow
open Kahler Function

variable {H X κ E F : Type*} [MetricSpace X] [CompactSpace X] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ} {a : ComplexCover (Fin n) κ X}

/-- Spatial coordinates and scalar fields for the chosen representatives.
Every smooth potential in the class occurs up to a constant. The choice of
coordinates is independent of the evolution operator. -/
structure CoverChart (H : Type*) (a : ComplexCover (Fin n) κ X)
    (ι : E →L[ℝ] F) where
  family : ContinuationEstimates.CoverFamily a H
  dim : 0 < n
  background : family.b.RegularLogVolume
  complete : ∀ φ, a.SmoothScalar φ → (∃ g, family.b.Represents g φ) →
    ∃ (h : H) (d : ℝ), family.φ h = fun x => φ x - d
  faithful : Injective family.φ
  distance : family.b.BackgroundDistance
  lower : Little.Realization X F
  coordinates : a.Coordinates ι lower

namespace CoverChart
variable {ι : E →L[ℝ] F} (f : CoverChart H a ι)

abbrev ev := f.lower.ev

omit [CompactSpace X] in
theorem potential_c3 (h : H) (i : κ) :
    ContDiffOn ℝ 3 (f.family.φ h ∘ a.e i) (a.e i).source :=
  ((f.family.represents h).smooth i).of_le (by norm_num)

/-- The same potential gives the global scalar and every local jet. -/
def coord (h : H) : E :=
  f.coordinates.equiv.symm
    (f.coordinates.pieces.ofContDiff f.distance f.lower.pos f.lower.lt (f.potential_c3 h))

theorem potential (h : H) (x : X) : f.ev x (ι (f.coord h)) = f.family.φ h x := by
  rw [ev, ← f.coordinates.ev, coord, f.coordinates.equiv.apply_symm_apply,
    f.coordinates.pieces.ev_ofContDiff]

variable (c : CoverChart H a ι)

include c in
theorem completeStrong : CompleteSpace E :=
  (completeSpace_congr (e := c.coordinates.equiv.toEquiv)
    c.coordinates.equiv.isUniformEmbedding).mpr inferInstance

include c in
theorem completeWeak : CompleteSpace F :=
  (completeSpace_congr (e := c.lower.equiv.toEquiv)
    c.lower.equiv.isUniformEmbedding).mpr inferInstance

include c in
theorem compact_inclusion : IsCompactOperator ι := by
  let := c.completeStrong
  exact c.lower.compact ι fun v => ComplexCover.lipschitz_of_chartBiLip
    c.distance.chartBiLip _ (c.coordinates.regular v)

end CoverChart

end PCF.Flow
