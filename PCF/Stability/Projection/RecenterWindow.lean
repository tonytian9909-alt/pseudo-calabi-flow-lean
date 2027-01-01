module

public import PCF.Stability.Projection.ManifoldLowEnergy
public import PCF.Stability.Projection.RecenterSizes
public import PCF.Stability.Projection.WindowCompactFamily
public import PCF.Stability.Projection.OrbitPullback
public import PCF.Stability.Projection.OriginalOrbitBounds
public import Kahler.HolderSpaces.UnitBallSmall
import Mathlib.Tactic.NormNum

/-! # Low energy on positive-time windows, Chen–Zheng Lemma 7.7

The family of targets is obtained from the density bound before a
minimizer or automorphism is chosen. The threshold depends on this
family, a positive waiting time, the desired order and the tolerance.
-/
@[expose] public section
namespace PCF.Flow
open Kahler Kahler.ComplexCover MeasureTheory NormalizedChart Spatial Set PCF.Flow.ParabolicTheory

variable {X κ : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] {n : ℕ} {a : ComplexCover (Fin n) κ X}
  {G : a.Form} (h : G.LocallyKahler)
local notation "μ" => (volume : Measure (Fin n → ℂ))
local notation "S" => State h.potential.onBalls μ

include h

/-- Energy and scalar representatives commute with both refinements. -/
theorem original_window_state (x : S) :
    x.val ∈ G.energySlice ∧ G.kEnergy x.val =
      h.potential.onBalls.mabuchi μ ((family h.potential.onBalls μ).u x) x.val := by
  let r := h.atlas.ballRechart
  let change := rechartState μ r h.potential
  obtain ⟨y,rfl⟩ := change.surjective x
  have slice : y.val ∈ G.energySlice := by
    rw [← h.energySlice_eq,NormalizedChart.energySlice_eq h.potential μ]
    exact y.property
  exact ⟨slice,(h.kEnergy_eq slice.1).symm.trans
    ((((family h.potential μ).represents y).kEnergy_eq μ).trans (rechart_mabuchi μ r y).symm)⟩

theorem recenter_window (hn : 0 < n) (crit : G.ConstantScalar)
    (ref : GlobalReferences h.potential h.smooth) (hd : h.potential.BackgroundDistance)
    (extra : FormLimitReferences G) :
    let d := ref.data hn hd μ (by norm_num) (by norm_num)
      (GlobalReferences.exponents hn).1 (GlobalReferences.gap hn)
    ∀ U, d.cover.model.FBound U → ∀ τ : ℝ, 0 < τ → ∀ k : ℕ, ∀ ε : ℝ, 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ interiorStates d.cover.model U τ, G.kEnergy x.val ≤ δ →
      ∀ ρ ∈ G.orbitSlice 0, (∀ y ∈ G.orbitSlice 0,
        G.halfScaledDistance x.val ρ ≤ G.halfScaledDistance x.val y) →
      ∀ σ : a.Aut₀, G.pullsPerturbation ρ 0 σ.val.val.toContinuousMap →
      ∀ α : ℝ, 0 ≤ α → α ≤ 1 → ∀ i, Bound α (Metric.ball 0 1) ε k
        (h.atlas.ballRefinement.localScalar ((x.val - ρ) ∘ (fun p => σ⁻¹ • p)) i) := by
  intro d U hf τ ht k ε pos
  let := hd.connected
  let b := h.potential
  let r := h.atlas.ballRechart
  have bp : (0:ℝ) < 1/4 := by norm_num
  have bl : (1:ℝ)/4 < 1 := by norm_num
  have est := ref.estimates hn hd μ bp bl (GlobalReferences.exponents hn).1 (GlobalReferences.gap hn)
  let := TopologicalSpace.induced d.cover.coord inferInstance
  obtain ⟨K,hK,sub,energy,ct⟩ := d.analysis.compact_interior_family
    h.atlas.ballRefinement_inside h.atlas.ballRefinement_unit est hf ht
  let f := d.cover.potentialMap
  have slice (x : S) : ⇑(f x) ∈ G.energySlice := (original_window_state h x).1
  have cont : ContinuousOn (fun x => G.kEnergy (f x)) K :=
    energy.congr fun x _ => (original_window_state h x).2
  obtain ⟨R,cap⟩ := hK.exists_bound_of_continuousOn ct
  have lo := (r.darvasLower_iff b μ).mpr (darvasLower_of_form h hn extra.distance)
  obtain ⟨C,high⟩ := recenter_sizes μ hd.onBalls h.smooth.onBalls hn bp bl
    (ref.orbit_preserves hn hd μ bp bl) lo h.atlas.ballRefinement_inside
    h.atlas.ballRefinement_unit d est hf ht (2*R) (2*(k+1))
  obtain ⟨η,hη,interp⟩ := small_holder (ι := ↥(h.atlas.ballCenters)) (E := Fin n → ℂ) k C pos
  obtain ⟨δ,hδ,small⟩ := uniform_low_energy h hn crit ref hd extra hK ct (fun x _ => slice x) cont hη
  refine ⟨δ,hδ,fun x hx low ρ mem near σ pull => ?_⟩
  have best (y) (hy : y ∈ G.orbitSlice 0) : G.distanceL2 x.val ρ ≤ G.distanceL2 x.val y :=
    (h.halfScaledDistance_le_iff_distanceL2 _ _ _ _).mp (near _ hy)
  have zero := h.zero_mem_energySlice
  have capx : G.distanceL2 0 x.val ≤ R :=
    h.distanceL2_le zero (slice x) fun p => by
      simpa only [Pi.zero_apply,sub_zero,Real.norm_eq_abs] using
        ((f x).norm_coe_le_norm p).trans (cap x (sub hx))
  have rad := (h.distanceL2_pseudoMetricOn.radius zero (slice x) mem.1
    (best _ (h.self_mem_orbitSlice zero))).trans (mul_le_mul_of_nonneg_left capx zero_le_two)
  obtain ⟨member,eq⟩ := OrbitBounds.transfer h mem
  let y : S := ⟨ρ,(NormalizedChart.energySlice_eq b.onBalls μ) ▸ member.1⟩
  let lift : a.Aut₀ ≃* h.atlas.ballRefinement.Aut₀ := h.compatible.aut₀Equiv.trans r.aut₀Equiv
  have fwd (s : a.Aut₀) (p : X) : lift s • p = s • p :=
    (r.aut₀Equiv_smul _ p).trans (h.compatible.aut₀Equiv_smul s p)
  have back : (fun p : X => (lift σ)⁻¹ • p) = (fun p : X => σ⁻¹ • p) := by
    rw [← map_inv]
    exact funext (fwd _)
  have pair := (h.orbitPull_onBalls ((family b.onBalls μ).represents y) mem.1 σ pull).1
  have cmp := eq.trans_le ((h.distanceL1_le_distanceL2 zero.1 mem.1.1).trans rad)
  have norms := high x hx y cmp (lift σ) (by rw [funext (fwd σ)]; exact pair)
  dsimp only at norms
  rw [back] at norms
  obtain ⟨_,_,rep⟩ := Form.smoothPotential_one_iff.mp (h.smoothPotential_iff.mpr mem.1.1)
  let v : C(X,ℝ) := ⟨ρ,rep.continuousPSH.continuous⟩
  have uniform := small x (sub hx) low v ⟨mem,best⟩
  refine interp _ norms.1 norms.2 (fun i p _ => ?_)
  let z := σ⁻¹ • h.atlas.ballRefinement.e i p
  have bd := (ContinuousMap.dist_apply_le_dist z).trans uniform.le
  rw [Real.dist_eq] at bd
  exact bd

end PCF.Flow
