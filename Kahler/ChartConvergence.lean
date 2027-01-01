module

public import Kahler.MetricDerivative
public import Kahler.RechartBounds

/-! # One exponential rate in every original complex chart

Only the scalar differences on the finite refinement have to be bounded.
No global frame, choice of metric extensions or bound on the initial time
slice is required. The derivative estimates below use the coordinate
operator norm for matrix fields.
-/
@[expose] public section
namespace Kahler.ComplexCover
open Set Spatial
open scoped ContDiff Matrix.Norms.Operator

variable {I κ X : Type*} [Fintype I] [DecidableEq I] [TopologicalSpace X]
  {a : ComplexCover I κ X}

/-- A fixed rate from time s for the scalar sup norm and all local smooth seminorms.
All representatives of the same scalar potentials give the same bounds. -/
def Potential.ExponentialFrom (b : a.Potential) (U : ℝ → X → ℝ) (ψ : X → ℝ)
    (δ s : ℝ) : Prop :=
    (∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ s, ∀ x, |U t x - ψ x| ≤ C * Real.exp (-δ * t)) ∧
    ∀ k : ℕ, ∀ i : κ, ∀ K : Set (I → ℂ), IsCompact K → K ⊆ (a.e i).source →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ s, ∀ {u v : a.Potential},
        b.Represents u (U t) → b.Represents v ψ →
        ∀ j ≤ k+2, ∀ l ≤ k, ∀ y ∈ K,
          ‖iteratedFDeriv ℝ j ((U t - ψ) ∘ a.e i) y‖ +
            ‖iteratedFDeriv ℝ l (u.metric i - v.metric i) y‖ ≤ C * Real.exp (-δ * t)

/-- One rate works for every positive waiting time. -/
def Potential.ExponentialTo (b : a.Potential) (U : ℝ → X → ℝ) (ψ : X → ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, 0 < s → b.ExponentialFrom U ψ δ s

variable [CompactSpace X] (a) (i : κ) {K : Set (I → ℂ)}

/-- Choose the cost before choosing the two metrics. The scalar comparison
loses no derivatives, the metric comparison uses exactly two. -/
theorem ballRefinement_metric_bound (compact : IsCompact K) (sub : K ⊆ (a.e i).source)
    (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : X → ℝ}, a.SmoothScalar f →
      ∀ {u v : a.Potential}, v.Represents u f → ∀ j ≤ k+2, ∀ l ≤ k, ∀ y ∈ K,
        ‖iteratedFDeriv ℝ j (f ∘ a.e i) y‖ +
          ‖iteratedFDeriv ℝ l (u.metric i - v.metric i) y‖ ≤
            C * ballNorm (a.ballRefinement.localScalar f) (k+2) := by
  obtain ⟨A,hA,cap⟩ := a.ballRefinement_bound i compact sub (k+2)
  have nn := Nat.cast_nonneg (α := ℝ) (Fintype.card I)
  refine ⟨A + Fintype.card I * A,add_nonneg hA (mul_nonneg nn hA),
    fun {_} hf {_ _} rep j hj l hl y hy => ?_⟩
  rw [add_mul,mul_assoc]
  exact add_le_add (cap hf j hj y hy) ((rep.metric_derivative hf (sub hy) l).trans
    (mul_le_mul_of_nonneg_left (cap hf _ (Nat.add_le_add_right hl 2) y hy) nn))

variable {a} {U : ℝ → X → ℝ} {ψ : X → ℝ}

theorem Potential.exponentialTo_of_balls (b : a.Potential) {δ : ℝ} (hd : 0 < δ)
    (sm : ∀ t : ℝ, 0 < t → a.SmoothScalar (U t - ψ))
    (rate : ∀ s : ℝ, 0 < s → ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ s,
      ballNorm (a.ballRefinement.localScalar (U t - ψ)) (k+2) ≤ C * Real.exp (-δ * t)) :
    b.ExponentialTo U ψ := by
  refine ⟨δ,hd,fun s hs => ⟨?_,?_⟩⟩
  · obtain ⟨C,hC,h⟩ := rate s hs 0
    exact ⟨C,hC,fun t ht x =>
      (a.ballRefinement_unit.point (sm t (hs.trans_le ht)).onBalls 2 x).trans (h t ht)⟩
  · intro k i K compact sub
    obtain ⟨C,hC,h⟩ := rate s hs k
    obtain ⟨A,hA,cap⟩ := a.ballRefinement_metric_bound i compact sub k
    refine ⟨A*C,mul_nonneg hA hC,fun t ht {_ _} p q j hj l hl y hy => ?_⟩
    rw [mul_assoc]
    exact (cap (sm t (hs.trans_le ht)) (q.diff p) j hj l hl y hy).trans
      (mul_le_mul_of_nonneg_left (h t ht) hA)

end Kahler.ComplexCover
