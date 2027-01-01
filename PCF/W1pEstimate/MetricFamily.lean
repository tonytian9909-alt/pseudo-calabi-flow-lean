module

public import PCF.Continuation.W1pToC2Alpha
public import PCF.W1pEstimate.Static.MetricSlice
import Mathlib.Tactic.Linarith

/-! # Applying the static metric comparison to a family

The comparison is independent of all evolution tests. The auxiliary trace
order is chosen before the slice. The bound A for the normalized potential may depend on
the uniform log-density bound but not on the slice or its gradient.
-/
@[expose] public section
namespace PCF.ContinuationEstimates
open MeasureTheory Kahler Static

variable {H X E : Type*} [MeasurableSpace X] [MetricSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {d : Equation H X} {a : Norms H d.n}
  {ν : Measure X} {μ : H → Measure X}

/-- The three orders are p (trace), a.p (moving gradient)
and a.q (background Sobolev). -/
structure MetricFamily (d : Equation H X) (a : Norms H d.n) (ν : Measure X) (μ : H → Measure X)
    (s : H → X → NormalPair (Fin d.n) E) : Prop where
  dimension : 0 < d.n
  density : ∀ h x, densityAt (s h x) = d.F h x
  fixed : ∀ h, a.background a.q h =
    sobolev ν a.q (d.F h) (fun x => fixedGradientAt (s h x))
  slices : ∃ p K : ℝ, 1 < p ∧ 0 ≤ K ∧ a.q ≤ p+1 ∧ (↑(d.n-1) : ℝ)*a.q ≤ p+1 ∧
    2*(p+1) ≤ a.p ∧ ∀ B : ℝ, 0 ≤ B → ∃ A : ℝ, ∀ h, (∀ x, |d.F h x| ≤ B) →
      MetricSlice ν (μ h) p A K (s h)

variable [CompactSpace X] [BorelSpace X] [IsFiniteMeasure ν]
  {s : H → X → NormalPair (Fin d.n) E}

/-- The chosen constant works for every h. The moving measure may be
unnormalized. Its mass is bounded using only exp B and the fixed volume. -/
theorem Comparison.of_potentials (m : MetricFamily d a ν μ s)
    (nonneg : ∀ h, 0 ≤ a.grad a.p h)
    (norm : ∀ h, a.grad a.p h ^ a.p = moment (μ h) a.p (fun x => Trace.gradientAt (s h x))) :
    Comparison d a := by
  obtain ⟨p, K, hp, hk, h₁, h₂, order, slices⟩ := m.slices
  intro B D
  let B' := max 0 B
  let D' := max 0 D
  have hb : 0 ≤ B' := le_max_left _ _
  obtain ⟨A, estimates⟩ := slices B' hb
  let V := max 1 (ν.real Set.univ * Real.exp B')
  have hv : 0 < V := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let Z := V + D' ^ a.p
  let b := Trace.parameters hp hk m.dimension hv A B'
  refine ⟨b.sobolevCost (ν.real Set.univ) B' a.q Z, ?_⟩
  intro h hf hg
  have f (x : X) : |d.F h x| ≤ B' := (hf x).trans (le_max_right _ _)
  have fd (x : X) : |densityAt (s h x)| ≤ B' := by rw [m.density]; exact f x
  have t := estimates h f
  let _ := finite_exp_density t.cf t.change
  have vol : (μ h).real Set.univ ≤ V :=
    (volume_exp_density_le t.cf t.change (fun x => (abs_le.mp (fd x)).2)).trans (le_max_right _ _)
  have high : moment (μ h) a.p (fun x => Trace.gradientAt (s h x)) ≤ D'^a.p := by
    rw [← norm h]
    exact Real.rpow_le_rpow (nonneg h) (hg.trans (le_max_right _ _)) (zero_le_one.trans a.p_gt.le)
  have hz := (moment_lower (μ := μ h) (by linarith : 0 ≤ 2*(p+1)) order
    t.cg (fun _ => Real.sqrt_nonneg _)).trans (add_le_add vol high)
  have hq : 0 < a.q := lt_of_le_of_lt (by positivity) a.q_gt
  rw [m.fixed, show d.F h = (fun x => densityAt (s h x)) from (funext (m.density h)).symm]
  exact MetricSlice.compare (s h) hp hk m.dimension hv hq h₁ h₂ hb fd t vol hz

end PCF.ContinuationEstimates
