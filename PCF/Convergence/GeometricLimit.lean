module

public import PCF.Equation.GeometricSolution
public import PCF.Properness.RechartState
public import PCF.Convergence.AtlasRate
public import PCF.Convergence.InteriorDecay
public import Kahler.ChartConvergence
public import Kahler.Energy.CscKShift

/-! # Return a normalized limit to the gauge of the original initial value

The initial energy fixes the constant of the limiting potential. There is
one exponent for the global scalar error and all local derivatives, with
no loss at the change from the ball cover to the original atlas.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow
open Kahler MeasureTheory Set PCF.Flow.ParabolicTheory

variable {X κ : Type*} [MetricSpace X] [Fintype κ] [MeasurableSpace X] [BorelSpace X]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {b : a.Potential}
  {ν : Measure (Fin n → ℂ)} [ν.IsAddHaarMeasure] {U : ℝ → X → ℝ} {φ : X → ℝ}

/-- Exponential convergence in the *unshifted* scalar coordinates.
The constant in the limit is fixed even for nonzero initial energy. -/
def CscKLimitOn (b : a.Potential) (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]
    (U : ℝ → X → ℝ) (E₀ : ℝ) (starts : Set ℝ) : Prop :=
  ∃ (ψ : X → ℝ) (v : a.Potential),
    b.Represents v ψ ∧ a.SmoothScalar ψ ∧ v.Smooth ∧ v.ConstantScalar ∧
    b.aubinMabuchi ν v ψ = E₀ ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ starts, b.ExponentialFrom U ψ δ s

/-- Arbitrary admissible initial data give every positive starting time. -/
abbrev CscKLimit (b : a.Potential) (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]
    (U : ℝ → X → ℝ) (E₀ : ℝ) : Prop :=
  CscKLimitOn b ν U E₀ (Ioi 0)

namespace NormalizedChart
variable [CompactSpace X] [Nonempty X]

/-- Retain the actual limiting function. This form also applies when the
initial value is just a strong coordinate, with regular slices only at
positive times. -/
theorem geometric_limit_at (hb : b.Smooth) (smU : ∀ t, 0 < t → a.SmoothScalar (U t))
    {E₀ : ℝ} {z : ℝ → State b.onBalls ν} {y : State b.onBalls ν}
    (value : ∀ t : ℝ, 0 < t → ∀ x, (z t).val x = U t x - E₀)
    (stat : ((family b.onBalls ν).u y).ConstantScalar)
    (rate : PositiveExponential (atlasErrors (c := family b.onBalls ν)
      a.ballRefinement_unit (fun h => h.property.1)) z y) :
    let ψ := fun x => y.val x - -E₀
    ∃ v, b.Represents v ψ ∧ a.SmoothScalar ψ ∧ v.Smooth ∧ v.ConstantScalar ∧
      b.aubinMabuchi ν v ψ = E₀ ∧ b.ExponentialTo U ψ := by
  let l : State b ν := (rechartState ν a.ballRechart b).symm y
  let v := (family b ν).u l
  let ψ := fun x => l.val x - -E₀
  have rep : b.Represents v l.val := (family b ν).represents l
  have p : b.Represents (v.shift (-E₀)) ψ := rep.shift _
  have sm : a.SmoothScalar ψ := fun i => (l.property.1 i).sub contDiffOn_const
  have curv : v.ConstantScalar := (rechart_cscK ν a.ballRechart l).mp stat
  refine ⟨_,p,sm,hb.of_represents p sm,curv.shift _,?_,?_⟩
  · exact (rep.aubinMabuchi_shift a.cutoffs ν (-E₀)).trans
      (by rw [show b.aubinMabuchi ν v l.val = 0 from normalized b ν l,zero_sub,neg_neg])
  obtain ⟨δ,hd,decay⟩ := rate
  apply b.exponentialTo_of_balls hd (fun t ht i => (smU t ht i).sub (sm i))
  intro s hs k
  obtain ⟨C,hC,h⟩ := decay s hs k
  refine ⟨C,hC,fun t ht => ?_⟩
  have eq : U t - ψ = (z t).val - y.val := by
    funext x
    rw [Pi.sub_apply, Pi.sub_apply, value t (hs.trans_le ht)]
    change U t x - (y.val x - -E₀) = _
    rw [sub_neg_eq_add,add_comm,← sub_sub]
  rw [eq]
  let err := atlasErrors (c := family b.onBalls ν) a.ballRefinement_unit (fun h => h.property.1)
  exact (le_add_of_nonneg_right (err.metric_nonneg k (z t) y)).trans (h t ht)

theorem geometric_limit (hb : b.Smooth) (sol : GeometricSolution b ν φ U)
    {E₀ : ℝ} {z : ℝ → State b.onBalls ν} {y : State b.onBalls ν}
    (value : ∀ t : ℝ, 0 < t → ∀ x, (z t).val x = U t x - E₀)
    (stat : ((family b.onBalls ν).u y).ConstantScalar)
    (rate : PositiveExponential (atlasErrors (c := family b.onBalls ν)
      a.ballRefinement_unit (fun h => h.property.1)) z y) : CscKLimit b ν U E₀ := by
  exact ⟨_,geometric_limit_at hb (fun _ ht => sol.slice ht) value stat rate⟩

end NormalizedChart
end PCF.Flow
