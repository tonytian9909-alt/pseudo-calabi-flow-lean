module

public import PCF.Stability.Projection.NormalizedOrbitCompact
public import PCF.Stability.Projection.CriticalDistance

/-! # Linear control and ellipticity of the normalized cscK orbit

The radius is fixed before any derivative order. The ellipticity
constant is independent of the order.
-/
@[expose] public section
namespace PCF.Flow
open Kahler Kahler.ComplexCover MeasureTheory Spatial

variable {X κ : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] {n : ℕ} {a : ComplexCover (Fin n) κ X}

/-- Bounds on a d₁ ball of the orbit. The derivative constants are
chosen before the potential and may depend on the order. -/
structure OrbitBounds (b : a.Potential) (D : ℝ) : Prop where
  sizes : ∀ k : ℕ, ∃ A : ℝ, 0 < A ∧ ∀ ρ ∈ (Form.metric b).orbitSlice 0,
    (Form.metric b).distanceL1 0 ρ ≤ D →
      ballNorm (a.localScalar ρ) k ≤ A * (Form.metric b).distanceL1 0 ρ
  elliptic : ∃ L : ℝ, ∀ ρ ∈ (Form.metric b).orbitSlice 0,
    (Form.metric b).distanceL1 0 ρ ≤ D → ∃ u, b.Represents u ρ ∧ b.ellipticity u ≤ L

namespace NormalizedChart
variable {b : a.Potential} (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]
  (hd : b.BackgroundDistance) (hb : b.Smooth) (hn : 0 < n)
  {β : ℝ} (pos : 0 < β) (lt : β < 1)

theorem orbitBounds (cs : b.ConstantScalar)
    (preserves : ∀ g : a.Aut₀, b.PreservesClass (fun x => g • x))
    (lo : Kahler.External.DarvasLower b ν)
    (inside : ∀ i, Metric.closedBall 0 2 ⊆ (a.e i).source) (atlas : a.UnitAtlas)
    (d : (chart b ν hd hb hn pos lt).ContinuationData ν) (e : d.cover.Estimates) (D : ℝ) :
    OrbitBounds b D := by
  let := pathMetric b ν
  let := action ν (b.aut₀Action preserves) hd.connected
  let high := d.analysis.higherData inside atlas
  let act := coverAction d.heat preserves lo
  let o := origin b ν
  have ho := high.isCscK (l := o) (origin_constantScalar b ν cs)
  let U := {x : State b ν | (∃ g : a.Aut₀, g • o = x) ∧ dist o x ≤ D}
  have geo := high.uniform_orbit e act ho o D
  have stat : ∀ h ∈ U, IsCscK d.cover.model high.obs h := by
    rintro _ ⟨⟨g,rfl⟩,_⟩
    exact high.smul_isCscK act.toPullback ho g
  have lift (ρ) (mem : ρ ∈ (Form.metric b).orbitSlice 0)
      (rad : (Form.metric b).distanceL1 0 ρ ≤ D) : ∃ h ∈ U, h.val = ρ := by
    change ρ ∈ (Form.metric b).orbitSlice o.val at mem
    rw [orbitSlice_eq_range ν hd o preserves] at mem
    obtain ⟨h,member,rfl⟩ := mem
    exact ⟨h,⟨member,(b.distanceL1_eq_darvasDistance ν (darvasPoint b ν o)
      (darvasPoint b ν h)).symm.trans_le rad⟩,rfl⟩
  constructor
  · intro k
    obtain ⟨A,ha,bound⟩ := high.critical_chartSize_le ho rfl lo stat geo k
    refine ⟨A,ha,fun ρ mem rad => ?_⟩
    obtain ⟨h,hh,rfl⟩ := lift ρ mem rad
    change _ ≤ A * (Form.metric b).distanceL1 o.val h.val
    rw [b.distanceL1_eq_darvasDistance ν (darvasPoint b ν o) (darvasPoint b ν h)]
    exact bound h hh
  · obtain ⟨L,ell⟩ := geo.2
    refine ⟨L,fun ρ mem rad => ?_⟩
    obtain ⟨h,hh,rfl⟩ := lift ρ mem rad
    exact ⟨_,(family b ν).represents h,ell h hh⟩

end NormalizedChart
end PCF.Flow
