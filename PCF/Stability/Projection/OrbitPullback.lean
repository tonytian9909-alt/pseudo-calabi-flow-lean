module

public import Kahler.BallRefinement
public import Kahler.FormSlice
public import Kahler.LocalOrbitPull
import Kahler.LocalSmoothPath
import Kahler.RechartRigidity

/-! # Pullback of the background on the ball atlas

Both changes of charts preserve the point map. An element of the orbit
is represented by the same normalized potential on all three covers.
-/
@[expose] public section
namespace Kahler.ComplexCover.Form.LocallyKahler

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι]
  [TopologicalSpace X] [T2Space X] [CompactSpace X] [MeasurableSpace X]
  {a : ComplexCover ι κ X} {G : a.Form}

theorem orbitPull_onBalls (h : G.LocallyKahler) {ρ : X → ℝ}
    {u : h.atlas.ballRefinement.Potential} (p : h.potential.onBalls.Represents u ρ)
    (hρ : ρ ∈ G.energySlice) (σ : a.Aut₀)
    (pull : G.pullsPerturbation ρ 0 σ.val.val.toContinuousMap) :
    h.potential.onBalls.MetricPull u (fun x => σ • x) ∧
      h.atlas.ballRefinement.MapsHolomorphically (fun x => σ • x) := by
  have mem : σ.val.val.toContinuousMap ∈
      connectedComponentIn a.biholomorphicMaps (ContinuousMap.id X) := by
    rw [← a.aut₀_biholomorphic]
    exact ⟨σ,rfl⟩
  have hol := h.compatible.symm.holomorphic
    (mapsHolomorphically_of_biholomorphic (connectedComponentIn_subset _ _ mem))
  have pair := (h.pullsPerturbation_iff h.smoothPotential_zero.charts hρ.1.charts mem).mpr pull
  obtain ⟨_,v,q⟩ := smoothPotential_one_iff.mp (h.smoothPotential_iff.mpr hρ.1)
  have localPull := (h.potential.represents_self.metricPull_iff_pair q
    hol.complexDifferentiable).mpr pair
  exact ⟨h.atlas.ballRechart.metricPull_of_represents hol h.potential.represents_self q
    h.potential.onBalls.represents_self p localPull,
    h.atlas.ballRechart.mapsHolomorphically_iff.mpr hol⟩

end Kahler.ComplexCover.Form.LocallyKahler
