module

public import Kahler.EnergyOrigin
public import Kahler.Energy.LocalCscKMinimum
public import Kahler.LocalProper
public import Kahler.Energy.MabuchiRecenter
public import Kahler.FormConstantScalar
public import Kahler.Energy.CoverMabuchiCocycle

/-! # Recentring relative to an individual pullback of the background

The energy increment across two potentials is unchanged when the
reference metric is carried back by the inverse map. This calculation
only requires the displayed pullback. Neither class preservation by
other automorphisms nor a nearest-point property enters.
-/
@[expose] public section
namespace Kahler.ComplexCover.Form
open MeasureTheory Set

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [MetricSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
  {a : ComplexCover ι κ X} {G : a.Form} {φ ρ : X → ℝ}

namespace LocallyKahler
variable (h : G.LocallyKahler)
include h
local notation "μ" => (volume : Measure (ι → ℂ))
local notation "B" => Form.metric h.potential

omit [Nonempty X] in
/-- Convert the minimum comparison to K-energy on the original atlas.
Only the background needs to have constant scalar curvature. -/
theorem kEnergy_nonneg_of_cscK [ConnectedSpace X] (hn : 0 < Fintype.card ι)
    (crit : G.ConstantScalar) (ref : G.BermanMinimum) (pos : G.smoothPotential 1 φ) :
    0 ≤ G.kEnergy φ := by
  obtain ⟨s,u,p⟩ := smoothPotential_one_iff.mp (h.smoothPotential_iff.mpr pos)
  have cs := (h.constantScalar_iff h (u := h.potential) (fun _ _ hy => h.metric hy)).mp crit
  have minimum := (h.bermanMinimum ref).inClass μ hn inferInstance h.smooth _ _ _ _
    h.potential.represents_self p (fun _ => contDiffOn_const) s cs
  rw [← h.kEnergy_eq pos,p.kEnergy_eq μ]
  rwa [sub_zero] at minimum

/-- Inverse pullback of a difference, preserving both the additive
normalization and the increment of the Mabuchi functional. -/
theorem recenter_increment (hφ : φ ∈ G.energySlice) (hρ : ρ ∈ G.energySlice) (σ : a.Aut₀)
    (pull : G.pullsPerturbation ρ 0 σ.val.val.toContinuousMap) :
    let w := (φ - ρ) ∘ (fun x => σ⁻¹ • x)
    w ∈ G.energySlice ∧ G.kEnergy w = G.kEnergy φ - G.kEnergy ρ := by
  intro w
  obtain ⟨s,u,p,eu⟩ := (Form.mem_energySlice_iff μ).mp (show ρ ∈ (B).energySlice by
    rwa [h.energySlice_eq])
  obtain ⟨t,v,q,ev⟩ := (Form.mem_energySlice_iff μ).mp (show φ ∈ (B).energySlice by
    rwa [h.energySlice_eq])
  let e : X ≃ X := MulAction.toPerm σ
  have hol (g : a.Aut₀) : h.atlas.MapsHolomorphically (fun x => g • x) :=
    h.compatible.symm.holomorphic
      ((a.aut₀_complex g).mapsHolomorphically (e := MulAction.toPerm g) (a.aut₀_complex g⁻¹))
  have mem : σ.val.val.toContinuousMap ∈
      connectedComponentIn a.biholomorphicMaps (ContinuousMap.id X) := by
    rw [← a.aut₀_biholomorphic]
    exact ⟨σ,rfl⟩
  have pair := (h.pullsPerturbation_iff h.smoothPotential_zero.charts hρ.1.charts mem).mpr pull
  have metric := (h.potential.represents_self.metricPull_iff_pair p
    (hol σ).complexDifferentiable).mpr pair
  have reg := h.potential.regularLogVolume_of_six (fun i => (h.smooth i).of_le (by simp))
  obtain ⟨z,r,ae,ke⟩ := p.recenter μ q e (hol σ).complexDifferentiable
    (hol σ⁻¹).complexDifferentiable metric
  have hz : w ∈ G.energySlice := by
    rw [← h.energySlice_eq]
    refine (Form.mem_energySlice_iff μ).mpr ⟨(hol σ⁻¹).regular le_rfl
      (fun i => (t i).sub (s i)),z,r,?_⟩
    refine ae.symm.trans ?_
    rw [← p.aubinMabuchi_cocycle h.atlas.cutoffs μ q,ev,eu,sub_zero]
  refine ⟨hz,?_⟩
  rw [← h.kEnergy_eq hz.1,← h.kEnergy_eq hφ.1,← h.kEnergy_eq hρ.1,q.kEnergy_eq μ,p.kEnergy_eq μ,
    p.mabuchi_cocycle h.atlas.cutoffs μ q reg,ke]
  exact r.kEnergy_eq μ

/-- The inverse representative shows that a nonnegative K-energy
vanishes on every normalized pullback. -/
theorem kEnergy_zero_of_pull
    (low : ∀ z ∈ G.energySlice, 0 ≤ G.kEnergy z)
    (hρ : ρ ∈ G.energySlice) (σ : a.Aut₀)
    (pull : G.pullsPerturbation ρ 0 σ.val.val.toContinuousMap) : G.kEnergy ρ = 0 := by
  obtain ⟨mem,eq⟩ := h.recenter_increment h.zero_mem_energySlice hρ σ pull
  have le := low _ mem
  rw [eq,G.kEnergy_zero,sub_nonneg] at le
  exact le_antisymm le (low _ hρ)

omit [Nonempty X] in
/-- Chen–Zheng, Lemma 7.6, with the normalized potential identified. -/
theorem recenter_of_cscK [ConnectedSpace X] (hn : 0 < Fintype.card ι)
    (crit : G.ConstantScalar) (ref : G.BermanMinimum)
    (hφ : φ ∈ G.energySlice) (hρ : ρ ∈ G.energySlice) (σ : a.Aut₀)
    (pull : G.pullsPerturbation ρ 0 σ.val.val.toContinuousMap) :
    let w := (φ - ρ) ∘ (fun x => σ⁻¹ • x)
    w ∈ G.energySlice ∧ G.kEnergy w = G.kEnergy φ := by
  have zero := h.kEnergy_zero_of_pull
    (fun _ hz => h.kEnergy_nonneg_of_cscK hn crit ref hz.1) hρ σ pull
  simpa only [zero,sub_zero] using h.recenter_increment hφ hρ σ pull

end LocallyKahler
end Kahler.ComplexCover.Form
