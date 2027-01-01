module

public import PCF.Stability.Projection.OriginalOrbitBounds
public import PCF.Stability.Projection.OrbitPullback
public import Kahler.AutLengthBound
public import Kahler.MetricPullDistance

/-! # The group estimate of Chen–Zheng Lemma 7.5

Apply the upper form estimate to the forward map whose pullback is
the prescribed metric. Its uniform Lipschitz constant is enough to
bound every such lift in a fixed left-invariant distance.
-/
@[expose] public section
namespace PCF.Flow.OrbitBounds
open Kahler Kahler.ComplexCover

variable {X κ : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] {n : ℕ} {a : ComplexCover (Fin n) κ X}
  {G : a.Form} (h : G.LocallyKahler) (hn : 0 < n) (hd : h.potential.BackgroundDistance)
  {D : ℝ} (bounds : OrbitBounds h.potential.onBalls D)

include hn hd bounds

theorem group_bound (d : a.Aut₀ → a.Aut₀ → ℝ)
    (cont : ContinuousAt (d 1) 1) (tri : ∀ f g h, d f h ≤ d f g + d g h)
    (left : ∀ f g h, d (f * g) (f * h) = d g h) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ ∈ G.orbitSlice 0, G.distanceL2 0 ρ ≤ D →
      ∀ σ : a.Aut₀, G.pullsPerturbation ρ 0 σ.val.val.toContinuousMap → d 1 σ ≤ C := by
  obtain ⟨L,ell⟩ := bounds.elliptic
  obtain ⟨C,cap⟩ := a.aut₀_leftInvariant_bound (Real.sqrt L).toNNReal d cont tri left
  refine ⟨max C 1,zero_lt_one.trans_le (le_max_right _ _),fun ρ mem rad σ pull => ?_⟩
  obtain ⟨member,eq⟩ := transfer h mem
  have cmp := eq.trans_le (h.distanceL1_le_distanceL2 h.smoothPotential_zero mem.1.1)
  obtain ⟨u,rep,est⟩ := ell ρ member (cmp.trans rad)
  obtain ⟨metric,hol⟩ := h.orbitPull_onBalls rep mem.1 σ pull
  exact (cap σ (metric.lipschitz_of_ellipticity hol hd.onBalls
    (by simpa using hn) est)).trans (le_max_left _ _)

end PCF.Flow.OrbitBounds
