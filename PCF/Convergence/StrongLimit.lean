module

public import PCF.Stability.CoverStability
public import PCF.Stability.Projection.StationaryState
public import PCF.Convergence.GeometricLimit
public import Kahler.ExponentialLimit
public import Kahler.RechartDistance

/-! # A nearby cscK limit in the unshifted initial-value coordinates

Both the trajectory and its limit are measured in the same strong space
as the initial perturbation. Exponential estimates use the original atlas.
No smooth geometry is read from the initial datum itself.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow.NormalizedChart
open Kahler MeasureTheory Set Filter
open scoped Topology

variable {X κ : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] {n : ℕ} {a : ComplexCover (Fin n) κ X}
  {b : a.Potential} (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure] {β : ℝ}

local notation "W" => a.ballRefinement.cutoffs

/-- The limit in the initial gauge is a smooth cscK potential, and
every pointwise subsequential limit of the scalar solution agrees with it. -/
def StrongLimit {H E F J : Type*} [Fintype J] {a' : ComplexCover (Fin n) J X}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ι : E →L[ℝ] F} (b : a.Potential) (c : CoverChart H a' ι) (u : ℝ → E) (w : E) : Prop :=
  let U := fun t x => c.ev x (ι (u t))
  let ψ := fun x => c.ev x (ι w)
  ∃ v, b.Represents v ψ ∧ a.SmoothScalar ψ ∧ v.Smooth ∧ v.ConstantScalar ∧
    b.ExponentialTo U ψ ∧ ∀ χ : X → ℝ, ∀ σ : ℕ → ℝ, Tendsto σ atTop atTop →
      (∀ x, Tendsto (fun j => U (σ j) x) atTop (𝓝 (χ x))) → ψ = χ

variable (hd : b.BackgroundDistance) (hb : b.Smooth) (hn : 0 < n)
  (pos : 0 < β) (lt : β < 1)

/-- Transport exponential estimates on the normalized positive-time
slices, including the additive constant in the limiting coordinate. -/
theorem restored_limit :
    let c := chart b.onBalls ν hd.onBalls hb.onBalls hn pos lt
    ∀ (d : c.ContinuationData ν) {z : (W).Strong β} {u : ℝ → (W).Strong β},
    c.GlobalSolution ν z u → (∀ t ∈ Ici 0, d.cover.energy (u t) = d.cover.energy z) →
    ∀ {y : State b.onBalls ν}, ((family b.onBalls ν).u y).ConstantScalar →
      ParabolicTheory.PositiveExponential (atlasErrors (c := family b.onBalls ν)
        a.ballRefinement_unit (fun h => h.property.1)) (d.cover.state ∘ d.cover.normalize ∘ u) y →
      StrongLimit b c u (c.restored y (d.cover.energy z)) := by
  intro c d z u sol energy y stat rate
  let U := fun t x => c.ev x ((W).inclusion β (u t))
  let path := d.cover.state ∘ d.cover.normalize ∘ u
  have smooth (t : ℝ) (h : 0 < t) : a.SmoothScalar (U t) :=
    a.ballRechart.compatible.smoothScalar_iff.mp (sol.slice h)
  have val (t : ℝ) (h : 0 < t) (x) : (path t).val x = U t x - d.cover.energy z := by
    rw [← energy t h.le]
    exact d.normalized_value sol h x
  have eq : (fun x => c.ev x ((W).inclusion β (c.restored y (d.cover.energy z)))) =
      fun x => y.val x - -d.cover.energy z := by
    exact funext (c.restored_value y (d.cover.energy z))
  obtain ⟨v,p,sm,reg,stat,_,exp⟩ := geometric_limit_at hb smooth val stat rate
  unfold StrongLimit
  dsimp only
  rw [eq]
  exact ⟨v,p,sm,reg,stat,exp,fun _ _ div conv => exp.eq_of_subsequence div conv⟩

end PCF.Flow.NormalizedChart
