module

public import Kahler.ChartAction
public import Kahler.CompactTranslation
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Compactly supported translations on a chart

The chart family and its inverse are jointly smooth in space and the
translation parameter. Their extensions act continuously on the ambient
space, and both fix the complement of a common compact set.
-/
@[expose] public section
noncomputable section
namespace Kahler
open Set Filter
open scoped Topology ContDiff

variable {W X : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [TopologicalSpace X]

structure ChartTranslation (e : OpenPartialHomeomorph W X) (y : W) where
  K : Set W
  compact : IsCompact K
  sub : K ⊆ e.source
  center : y ∈ e.source
  α : W → W ≃ₜ W
  smooth : ContDiff ℝ ∞ (fun p : W × W => α p.1 p.2)
  smooth_inv : ContDiff ℝ ∞ (fun p : W × W => (α p.1).symm p.2)
  fix : ∀ a z, z ∉ K → α a z = z
  zero_local : ∀ z, α 0 z = z
  joint : ∀ᶠ p : W × W in 𝓝 (0,y), α p.1 p.2 = p.2 + p.1
  σ : W → X ≃ₜ X
  continuous : Continuous (fun p : W × X => σ p.1 p.2)
  continuous_inv : Continuous (fun p : W × X => (σ p.1).symm p.2)
  chart : ∀ a z, z ∈ e.source → σ a (e z) = e (α a z)
  outside : ∀ a x, x ∉ e '' K → σ a x = x

namespace ChartTranslation

variable {e : OpenPartialHomeomorph W X} {y : W} (t : ChartTranslation e y)

theorem zero (x : X) : t.σ 0 x = x := by
  by_cases h : x ∈ e '' t.K
  · obtain ⟨z, hz, rfl⟩ := h
    rw [t.chart _ _ (t.sub hz), t.zero_local]
  exact t.outside _ _ h

theorem translation : ∀ᶠ a in 𝓝 (0 : W), ∀ᶠ z in 𝓝 y, t.α a z = z + a := by
  obtain ⟨U,hU,V,hV,eq⟩ := mem_nhds_prod_iff.mp t.joint
  filter_upwards [hU] with a ha
  filter_upwards [hV] with z hz using eq (show (a,z) ∈ U ×ˢ V from ⟨ha,hz⟩)

theorem local_eq : ∀ᶠ a in 𝓝 (0 : W), t.σ a (e y) = e (y + a) := by
  filter_upwards [t.translation] with a ha
  rw [t.chart _ _ t.center, ha.self_of_nhds]

theorem maps (a : W) : MapsTo (t.α a) e.source e.source := by
  intro z hz
  by_contra out
  have eq := (t.α a).injective (t.fix a _ (fun h => out (t.sub h)))
  exact out (eq.symm ▸ hz)

theorem maps_inv (a : W) : MapsTo (t.α a).symm e.source e.source := by
  intro z hz
  by_contra out
  have eq := (t.α a).apply_symm_apply z
  rw [t.fix a _ (fun h => out (t.sub h))] at eq
  exact out (eq.symm ▸ hz)

theorem chart_inv (a z : W) (hz : z ∈ e.source) :
    (t.σ a).symm (e z) = e ((t.α a).symm z) := by
  apply (t.σ a).symm_apply_eq.mpr
  rw [t.chart _ _ (t.maps_inv a hz), (t.α a).apply_symm_apply]

theorem outside_inv (a : W) (x : X) (hx : x ∉ e '' t.K) : (t.σ a).symm x = x :=
  (t.σ a).symm_apply_eq.mpr (t.outside a x hx).symm

end ChartTranslation

def chartTranslation [FiniteDimensional ℝ W] [T2Space X] (e : OpenPartialHomeomorph W X)
    (y : W) (hy : y ∈ e.source) : ChartTranslation e y := by
  apply Classical.choice
  obtain ⟨K, hk, sub, α, smooth, inv, fix, zero, move⟩ :=
    compact_translation (e.open_source.mem_nhds hy)
  obtain ⟨σ, c, ci, chart, outside⟩ := chart_action e hk sub α fix smooth.continuous inv.continuous
  exact ⟨⟨K, hk, sub, hy, α, smooth, inv, fix, zero, move, σ, c, ci, chart, outside⟩⟩

end Kahler
