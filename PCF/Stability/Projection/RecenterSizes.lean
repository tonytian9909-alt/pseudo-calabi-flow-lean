module

public import PCF.Stability.Projection.NormalizedOrbitCompact
public import PCF.Stability.Projection.RecenterWindows

/-! # Higher derivative bounds after changing the background

Move the entire flow window by a single automorphism. Its displacement
controls the density of the translated background. This avoids estimating
high derivatives of a varying choice of automorphisms.
-/
@[expose] public section
namespace PCF.Flow
open Kahler Kahler.ComplexCover MeasureTheory Spatial PCF.Flow.ParabolicTheory Set

variable {X κ : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] {n : ℕ} {a : ComplexCover (Fin n) κ X}

namespace NormalizedChart
variable {b : a.Potential} (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]
  (hd : b.BackgroundDistance) (hb : b.Smooth) (hn : 0 < n)
  {β : ℝ} (pos : 0 < β) (lt : β < 1)

theorem recenter_sizes
    (preserves : ∀ g : a.Aut₀, b.PreservesClass (fun x => g • x))
    (lo : Kahler.External.DarvasLower b ν)
    (inside : ∀ i, Metric.closedBall 0 2 ⊆ (a.e i).source) (atlas : a.UnitAtlas)
    (d : (chart b ν hd hb hn pos lt).ContinuationData ν) (e : d.cover.Estimates)
    {U : Set (State b ν)} (hf : d.cover.model.FBound U) {τ : ℝ} (ht : 0 < τ)
    (D : ℝ) (k : ℕ) :
    ∃ B : ℝ, ∀ x ∈ interiorStates d.cover.model U τ, ∀ ρ : State b ν,
      (Form.metric b).distanceL1 0 ρ.val ≤ D → ∀ g : a.Aut₀,
      b.MetricPull ((family b ν).u ρ) (fun p => g • p) →
      let f := a.localScalar ((x.val - ρ.val) ∘ (fun p => g⁻¹ • p))
      OnBalls f ∧ ballNorm f k ≤ B := by
  let := pathMetric b ν
  let := action ν (b.aut₀Action preserves) hd.connected
  let high := d.analysis.higherData inside atlas
  let act := coverAction d.heat preserves lo
  let o := origin b ν
  obtain ⟨B,bound⟩ := (high.uniform_recentered e act hf ht D).1 k
  refine ⟨B,fun x hx ρ rad g pull => ?_⟩
  have base : g⁻¹ • o = ρ := by
    have p := pull_background ν (b.aut₀Action preserves) g⁻¹
    rw [inv_inv] at p
    exact pull_unique ν hd.connected (h := g⁻¹ • o) (k := ρ) p pull
  have disp : dist o (g • o) ≤ D := by
    rw [← act.isom g⁻¹ o (g • o),base,inv_smul_smul,dist_comm]
    exact (b.distanceL1_eq_darvasDistance ν (darvasPoint b ν o)
      (darvasPoint b ν ρ)).symm.trans_le rad
  have formula (y : State b ν) (p : X) : (g • y).val p =
      (g • o).val p + y.val (g⁻¹ • p) :=
    act.toPullback.potential d.analysis.normalized g y p
  have eq : (x.val - ρ.val) ∘ (fun p => g⁻¹ • p) = (g • x).val := by
    funext p
    have key := formula ρ p
    rw [← base,smul_inv_smul,base] at key
    change (0:ℝ) = _ at key
    rw [Function.comp_apply,Pi.sub_apply,formula,sub_eq_add_neg,add_comm]
    exact congrArg (· + x.val (g⁻¹ • p)) (eq_neg_of_add_eq_zero_left key.symm).symm
  dsimp only
  rw [eq]
  exact ⟨atlas.scalar (g • x).property.1,bound _ ⟨g,disp,x,hx,rfl⟩⟩

end NormalizedChart
end PCF.Flow
