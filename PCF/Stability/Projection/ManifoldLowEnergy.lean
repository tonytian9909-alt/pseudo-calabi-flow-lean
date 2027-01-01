module

public import PCF.Stability.Projection.OrbitMinimum
public import PCF.Stability.Projection.ManifoldOrbit
public import PCF.Stability.Projection.CompactSublevel
public import Kahler.PathDistance.MabuchiProjectionLimit
public import Kahler.PathDistance.MabuchiNearest
import Kahler.CoverPSH

/-! # Uniform part of Chen–Zheng Lemma 7.7

The compact family can have a stronger topology than uniform convergence.
We only need continuity of its potentials in the uniform topology and
continuity of K-energy in the parameter. All minimizing choices are
controlled at once, without making a continuous selection.
-/
@[expose] public section
namespace PCF.Flow
open Kahler Kahler.ComplexCover Set Filter
open scoped Manifold ContDiff Topology

variable {T X : Type*} [TopologicalSpace T] {n : ℕ}

section Form
variable [MetricSpace X] [CompactSpace X] [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X]
  {κ : Type*} [Fintype κ] {a : ComplexCover (Fin n) κ X} {G : a.Form}

theorem uniform_low_energy (h : G.LocallyKahler) (hn : 0 < n) (crit : G.ConstantScalar)
    (ref : GlobalReferences h.potential h.smooth) (hd : h.potential.BackgroundDistance)
    (extra : FormLimitReferences G) {K : Set T} {f : T → C(X,ℝ)}
    (compact : IsCompact K) (ct : ContinuousOn f K) (slice : ∀ t ∈ K, ⇑(f t) ∈ G.energySlice)
    (energy : ContinuousOn (fun t => G.kEnergy (f t)) K) {ε : ℝ} (pos : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ K, G.kEnergy (f t) ≤ δ → ∀ ρ : C(X,ℝ),
      (⇑ρ ∈ G.orbitSlice 0 ∧ ∀ y ∈ G.orbitSlice 0, G.distanceL2 (f t) ρ ≤ G.distanceL2 (f t) y) →
      dist (f t) ρ < ε := by
  have cover := compact_orbit_of_form h hn crit ref hd extra.distance extra.rigidity
  refine PCF.ParabolicTheory.Stability.small_on_sublevel (F := fun t ρ => dist (f t) ρ)
    (P := fun t (ρ : C(X,ℝ)) => ⇑ρ ∈ G.orbitSlice 0 ∧ ∀ y ∈ G.orbitSlice 0,
      G.distanceL2 (f t) ρ ≤ G.distanceL2 (f t) y) compact energy ?_ pos
  intro t ht low l lim ev
  have mem := (kEnergy_le_zero_iff_orbit h hn crit ref hd extra.minimum extra.rigidity
    (slice t ht)).mp low
  have target : Tendsto (fun i : T × C(X,ℝ) => f i.1) l (𝓝 (f t)) :=
    (ct t ht).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨lim,ev.mono fun _ hq => hq.1⟩)
  have near := h.tendsto_nearest_uniform (by simpa using hn) extra.distance cover mem
    target (ρ := Prod.snd) (ev.mono fun i hi => ⟨slice _ hi.1,hi.2⟩)
  simpa only [dist_self] using target.dist near

end Form

section Manifold
variable [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
  [MeasurableSpace X] [BorelSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ∞ X] {g : HermitianField (Fin n) X}
local notation "G" => g.toForm

/-- Uniform smallness after every inverse pullback supplied by (7.6).
No quantitative control on the group element is needed at order zero. -/
theorem manifold_low_energy (B : g.IsKahler) (hn : 0 < n) (crit : g.fullForm.ConstantScalar)
    {K : Set T} {f : T → C(X,ℝ)} (compact : IsCompact K) (ct : ContinuousOn f K)
    (slice : ∀ t ∈ K, ⇑(f t) ∈ (G).energySlice)
    (energy : ContinuousOn (fun t => (G).kEnergy (f t)) K) {ε : ℝ} (pos : 0 < ε) :
    let h := B.toForm.locallyKahler
    let b := h.potential
    letI := b.chartMetric
    GlobalReferences b h.smooth → FormLimitReferences (G) →
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ K, (G).kEnergy (f t) ≤ δ →
      ∀ ρ ∈ (G).orbitSlice 0, (∀ y ∈ (G).orbitSlice 0,
        (G).halfScaledDistance (f t) ρ ≤ (G).halfScaledDistance (f t) y) →
      ∀ σ : (ComplexCover.of_manifold (Fin n) X).Aut₀, ∀ x : X,
        |(⇑(f t) - ρ) (σ⁻¹ • x)| < ε := by
  intro h b
  let := b.chartMetric
  intro ref extra
  obtain ⟨δ,posδ,small⟩ := uniform_low_energy h hn (B.constantScalar_iff.mp crit) ref
    b.chartMetric_background extra compact ct slice energy pos
  refine ⟨δ,posδ,fun t ht low ρ mem near σ x => ?_⟩
  obtain ⟨_,_,rep⟩ := Form.smoothPotential_one_iff.mp (h.smoothPotential_iff.mpr mem.1.1)
  let r : C(X,ℝ) := ⟨ρ,rep.continuousPSH.continuous⟩
  have bound := small t ht low r ⟨mem,fun y hy =>
    (h.halfScaledDistance_le_iff_distanceL2 _ _ _ _).mp (near y hy)⟩
  rw [Pi.sub_apply,← Real.dist_eq]
  exact (ContinuousMap.dist_apply_le_dist (σ⁻¹ • x)).trans_lt bound

end Manifold
end PCF.Flow
