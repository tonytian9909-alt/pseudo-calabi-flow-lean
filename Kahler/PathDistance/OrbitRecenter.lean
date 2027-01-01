module

public import Kahler.Energy.MabuchiOrbitEnergy
public import Kahler.PathDistance.MabuchiIsometry
import Kahler.CoverMapComposition
import Kahler.CoverPartition
import Kahler.CoverSubstitution
import Kahler.IncrementCocycle

/-! # Moving an orbit representative to the origin

One normalized pullback of the background determines the affine lift
of the same automorphism on the entire zero-energy slice. Composition
transports every orbit competitor. This uses no choice of representatives
for other automorphisms.
-/
@[expose] public section
namespace Kahler.ComplexCover.Form.LocallyKahler
open MeasureTheory

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [MetricSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
  {a : ComplexCover ι κ X} {G : a.Form} (h : G.LocallyKahler) {φ ρ : X → ℝ}
local notation "μ" => (volume : Measure (ι → ℂ))
local notation "B" => Form.metric h.potential
include h

omit [Fintype κ] [Nonempty X] [BorelSpace X] in
private theorem restrict_pair (hφ : φ ∈ G.energySlice) (hρ : ρ ∈ G.energySlice)
    (σ : a.Aut₀) :
    (B).pullsPerturbation ρ φ σ.val.val.toContinuousMap ↔
      G.pullsPerturbation ρ φ σ.val.val.toContinuousMap := by
  apply h.pullsPerturbation_iff hφ.1.charts hρ.1.charts
  rw [← a.aut₀_biholomorphic]
  exact ⟨σ,rfl⟩

/-- The affine pullback preserves the zero-energy normalization. The
relative energy of the pulled perturbation is measured from ρ. -/
theorem pull_normalized (hφ : φ ∈ G.energySlice) (hρ : ρ ∈ G.energySlice) (σ : a.Aut₀)
    (pull : G.pullsPerturbation ρ 0 σ.val.val.toContinuousMap) :
    let z := ρ + φ ∘ (fun x => σ • x)
    z ∈ G.energySlice ∧ G.pullsPerturbation z φ σ.val.val.toContinuousMap := by
  intro z
  obtain ⟨s,u,p,eu⟩ := (Form.mem_energySlice_iff μ).mp (show ρ ∈ (B).energySlice by
    rwa [h.energySlice_eq])
  obtain ⟨t,v,q,ev⟩ := (Form.mem_energySlice_iff μ).mp (show φ ∈ (B).energySlice by
    rwa [h.energySlice_eq])
  have hol := h.compatible.symm.holomorphic (a.aut₀_hol σ)
  have pair := (h.restrict_pair h.zero_mem_energySlice hρ σ).mpr pull
  have metric := (h.potential.represents_self.metricPull_iff_pair p
    hol.complexDifferentiable).mpr pair
  obtain ⟨w,r,moving⟩ := metric.exists_representative hol q
  have rep : h.potential.Represents w z := p.add r
  have slice : z ∈ G.energySlice := by
    rw [← h.energySlice_eq]
    refine (Form.mem_energySlice_iff μ).mpr ⟨fun i => (s i).add (hol.regular le_rfl t i),w,rep,?_⟩
    have eq := q.aubinMabuchi_pull h.atlas.cutoffs μ r _ rfl
      (metric.substitution μ hol (MulAction.toPerm σ).bijective) (metric.segmentPull hol moving).ratio
    have diff := p.aubinMabuchi_cocycle h.atlas.cutoffs μ rep
    rw [eu,sub_zero,show z - ρ = φ ∘ (fun x => σ • x) from add_sub_cancel_left _ _] at diff
    exact diff.trans (eq.trans ev)
  exact ⟨slice,(h.restrict_pair hφ slice σ).mp
    (q.pair_of_metricPull rep hol.complexDifferentiable moving)⟩

omit [Nonempty X] in
/-- Compose a normalized pullback with the witness for orbit membership. -/
theorem orbitSlice_of_pull (hφ : φ ∈ G.orbitSlice 0) (hρ : ρ ∈ G.energySlice)
    (σ : a.Aut₀) (pull : G.pullsPerturbation ρ φ σ.val.val.toContinuousMap) :
    ρ ∈ G.orbitSlice 0 := by
  obtain ⟨_,u,p⟩ := smoothPotential_one_iff.mp (h.smoothPotential_iff.mpr hφ.1.1)
  obtain ⟨_,v,q⟩ := smoothPotential_one_iff.mp (h.smoothPotential_iff.mpr hρ.1)
  have hol := h.compatible.symm.holomorphic (a.aut₀_hol σ)
  have pair := (h.restrict_pair hφ.1 hρ σ).mpr pull
  have moving := (p.metricPull_iff_pair q hol.complexDifferentiable).mpr pair
  rw [← h.orbitSlice_eq h.smoothPotential_zero.charts] at hφ ⊢
  obtain ⟨_,τ,ht⟩ := (h.potential.represents_self.mem_orbitSlice_iff p).mp hφ
  refine (h.potential.represents_self.mem_orbitSlice_iff q).mpr
    ⟨h.energySlice_eq.symm ▸ hρ,(h.compatible.aut₀Equiv σ)⁻¹ * τ,?_⟩
  rw [mul_inv_rev,inv_inv]
  simp_rw [mul_smul,h.compatible.aut₀Equiv_smul]
  exact ht.comp (h.atlas.aut₀_hol τ⁻¹) hol moving

omit [Nonempty X] in
/-- Center at a nearest potential using any lift of it. The origin is
nearest to the new target and the residual distance is unchanged. The
argument is static and requires neither uniqueness nor curvature bounds. -/
theorem recenter_nearest [ConnectedSpace X] (hφ : φ ∈ G.energySlice)
    (mem : ρ ∈ G.orbitSlice 0) (σ : a.Aut₀)
    (pull : G.pullsPerturbation ρ 0 σ.val.val.toContinuousMap)
    (near : ∀ y ∈ G.orbitSlice 0, G.distanceL2 φ ρ ≤ G.distanceL2 φ y) :
    let w := (φ - ρ) ∘ (fun x => σ⁻¹ • x)
    w ∈ G.energySlice ∧ (∀ y ∈ G.orbitSlice 0, G.distanceL2 w 0 ≤ G.distanceL2 w y) ∧
      G.distanceL2 w 0 = G.distanceL2 φ ρ := by
  intro w
  have hw : w ∈ G.energySlice := (h.recenter_increment hφ mem.1 σ pull).1
  have back : ρ + w ∘ (fun x => σ • x) = φ := by
    funext x
    simp [w]
  have pw := (h.pull_normalized hw mem.1 σ pull).2
  rw [back] at pw
  have residual := (h.distanceL2_pull hw h.zero_mem_energySlice hφ mem.1 σ pw pull).symm
  refine ⟨hw,fun y hy => ?_,residual⟩
  obtain ⟨hz,pz⟩ := h.pull_normalized hy.1 mem.1 σ pull
  rw [residual,← h.distanceL2_pull hw hy.1 hφ hz σ pw pz]
  exact near _ (h.orbitSlice_of_pull hy hz σ pz)

end Kahler.ComplexCover.Form.LocallyKahler
