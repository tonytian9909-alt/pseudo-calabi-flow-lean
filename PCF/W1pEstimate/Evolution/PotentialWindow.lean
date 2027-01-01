module

public import PCF.W1pEstimate.Evolution.PressureConstants

/-! # The two potential tests on the same time window

Use the same local velocity, the same moving volume, the same approximation
and the same unweighted background gradient moment for both balances.
-/
@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.Pressure.Geometry.Order
open MeasureTheory Measure Kahler TimeIntegral Potential Set

variable {n : ℕ} {g : Geometry n} {w : ℝ → ℝ}
  {X E : Type*} [MetricSpace X] [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {t s L : ℝ} {ν : Measure X} {a : ℝ → Slice X} {u v P : ℝ → X → ℝ}
  {o : g.Order} {σ : SmoothingScale w o.parameters.allowance}

/-- Local information on the open window. The order is the same in
the two estimates, but the weights and their exponents are distinct. -/
structure PotentialSlice (o : g.Order) (σ : SmoothingScale w o.parameters.allowance)
    (a : ℝ → Slice X) (P u v : ℝ → X → ℝ) (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] (t : ℝ) where
  q : X → TimeChart n E t g.R₀
  smooth : X → E → ℂ
  offset : ℝ
  agrees : ∀ x, ((q x).P (q x).s.x).re = P t x - offset
  trace : ∀ x, (a t).R x = 1 + Wedge.trace (q x).s.w
  grad : Gradient.OnSlice (k := o.config) ⟨q, smooth⟩ (a t).μ
    (moment (a t).μ o.parameters.order (fun x => ((q x).s.normSq (q x).s.phi (q x).s.x).re))
    v (fun j => (a j).F) (o.error σ) σ.r
  lap : Forward.OnSlice (a t).μ u (fun j => (a j).F) q smooth g.b g.lap
    g.P₀ o.parameters.order (o.error σ) σ.r g.V

/-- The time regularity shared by the gradient, forward trace and
density tests. The log-density velocity is supplied just once. -/
structure RegularWindow (o : g.Order) (ν : Measure X) (a : ℝ → Slice X)
    (u v : ℝ → X → ℝ) (s L : ℝ) : Prop where
  family : Family ν (fun j => (a j).μ) (fun j => (a j).u o.δ)
    (fun j => (a j).F) (Ico s (s+L))
  gradient : ContinuousOn (Function.uncurry v) (Ico s (s+L) ×ˢ univ)
  trace : ContinuousOn (Function.uncurry u) (Ico s (s+L) ×ˢ univ)
  dv : ContinuousOn (Function.uncurry (speed v)) (Ioo s (s+L) ×ˢ univ)
  du : ContinuousOn (Function.uncurry (speed u)) (Ioo s (s+L) ×ˢ univ)
  dF : ContinuousOn (Function.uncurry (speed (fun j => (a j).F))) (Ioo s (s+L) ×ˢ univ)
  density : ContinuousOn (Function.uncurry (speed (fun j => (a j).u o.δ)))
    (Ioo s (s+L) ×ˢ univ)

variable [BorelSpace X] [CompactSpace X] [IsFiniteMeasure ν]

theorem RegularWindow.potential (h : RegularWindow o ν a u v s L)
    (charts : ∀ t ∈ Ioo s (s+L), Nonempty (PotentialSlice o σ a P u v E t)) :
    Window (fun j => (a j).μ) u s L o.parameters.order g.V ∧
    (∀ t ∈ Ioo s (s+L), ∀ x, (a t).R x ≤ (o.costs σ).M * (u t x ^ o.parameters.n + 1)) ∧
    PotentialInput o.parameters (o.costs σ) σ.W σ.r s L a P u := by
  classical
  let c := fun t ht => Classical.choice (charts t ht)
  let μ := fun j => (a j).μ
  let F := fun j => (a j).F
  let I := Ico s (s+L)
  let N := fun t => if ht : t ∈ Ioo s (s+L) then moment (μ t) o.parameters.order
    (fun x => let r := ((c t ht).q x).s; (r.normSq r.phi r.x).re) else 0
  have V (t) (ht : t ∈ Ioo s (s+L)) := (c t ht).lap.volume
  have uf : Family ν μ u F I := ⟨h.family.density, h.trace, h.family.logs⟩
  have vf : Family ν μ v F I := ⟨h.family.density, h.gradient, h.family.logs⟩
  have um : Moving ν μ u F I :=
    moving_of_charts (n := n) (E := E) (R₀ := g.R₀) uf
      (by simpa only [I, interior_Ico] using h.du) (by simpa only [I, interior_Ico] using h.dF)
      (fun z => Forward.test z.s (o.lam σ) z.u) (fun z => z.trace_diff (o.lam σ)) (by
        rw [show _root_.interior I = Ioo s (s+L) from interior_Ico]
        intro t ht x
        exact ⟨(c t ht).q x, (c t ht).lap.test x, (c t ht).lap.logs x⟩)
  refine ⟨Window.of_family uf (zero_le_one.trans o.parameters.order_large.le) V
    (fun t ht x => ((c t ht).lap.positive g.dimension x).le), ?_, N, v, ?_, ?_⟩
  · intro t ht x
    let z := c t ht
    exact o.comparison σ (z.q x) (z.lap.potential x) (z.lap.density x)
      (z.trace x) (z.lap.test x).self_of_nhds
  · apply Gradient.tests_of_charts (E := E) o.config σ.pos vf h.dv h.dF V
    intro t ht
    refine ⟨⟨(c t ht).q, (c t ht).smooth⟩, ?_⟩
    rw [show N t = _ from dite_eq_left ht]
    exact (c t ht).grad
  · intro t ht _ _ _ _
    exact (c t ht).lap.tested (o.forward_costs σ) um
      (by rwa [show _root_.interior I = Ioo s (s+L) from interior_Ico]) (dite_eq_left ht)

end PCF.ContinuationEstimates.Pressure.Geometry.Order
