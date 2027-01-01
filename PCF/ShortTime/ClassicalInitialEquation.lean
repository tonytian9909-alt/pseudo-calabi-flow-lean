module

public import PCF.ShortTime.ManifoldClassicalInitial
public import PCF.ShortTime.ClassicalFromStrong

/-! # The scalar pseudo-Calabi equation for ordinary Hölder initial data

The pressure is exponentially normalized. The initial Hessian and
one-sided time derivative occur in the equation even at time zero.
The limit and its exponential estimates use the original atlas.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow
open Kahler MeasureTheory NormalizedChart Set
open scoped Manifold ContDiff

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X] {n : ℕ}
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ∞ X]
  {g : HermitianField (Fin n) X} (K : g.IsKahler) (hn : 0 < n)
  {α β : ℝ} (pos : 0 < β) (gap : β < α) (lt : α < 1)

include hn pos gap lt in
/-- A statement in scalar functions, with no initial jet or abstract evolution
operator in the hypotheses. The scalar solution is fixed before properness. -/
theorem manifold_classical_flow {q : ℝ} (hq : 2 * (n : ℝ) < q)
    (hgap : β < 1 - 2 * (n : ℝ) / q) :
    let h := K.toForm.locallyKahler
    let b := h.potential
    letI := b.chartMetric
    GlobalReferences b h.smooth β q → ∀ φ : X → ℝ,
      h.atlas.ChartC2Holder α φ → (ComplexCover.Form.metric b).positivePerturbation φ →
      ∃ U P v : ℝ → X → ℝ, U 0 = φ ∧
        ParabolicTheory.C2Flow b.onBalls (Ici 0) (b.onBalls.meanScalar volume) U P v ∧
        (∀ t ∈ Ici 0, (∫ x, Real.exp (P t x) ∂b.onBalls.probability volume) = 1) ∧
        (LimitReferences b → (ComplexCover.Form.metric b).ProperModulo →
          ∃ ψ p, b.Represents p ψ ∧ h.atlas.SmoothScalar ψ ∧ p.Smooth ∧
            p.ConstantScalar ∧ b.ExponentialTo U ψ) := by
  intro h b
  let := b.chartMetric
  intro ref φ reg adm
  obtain ⟨z,u,v,initial,both,conv⟩ :=
    manifold_classical_potential K hn pos gap lt hq hgap ref φ reg adm
  let c := chart b.onBalls volume b.chartMetric_background.onBalls h.smooth.onBalls
    hn pos (gap.trans lt)
  let d := ref.data hn b.chartMetric_background volume pos (gap.trans lt) hq hgap
  let x := Classical.arbitrary X
  have sol := (c.exponentialEvolves_iff volume x d.heat _ _).mp both.2.2.2.1
  refine ⟨_,_,_,?_,c.c2Flow_of_solution volume x d.heat sol,?_,?_⟩
  · rw [both.2.2.1]
    exact funext initial
  · intro t ht
    exact ((c.exponential_pressure_iff volume x (c.solvable_of_heat volume d.heat)
      (sol.adm ht) _).mp rfl).2
  · intro extra proper
    obtain ⟨w,_,k,lim,_⟩ := conv extra proper
    obtain ⟨p,rep,sm,hp,crit,rate,_⟩ := lim
    exact ⟨_,p,rep,sm,hp,crit,rate⟩

end PCF.Flow
