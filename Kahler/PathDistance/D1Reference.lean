module

public import Kahler.PathDistance.D1Metric
public import Kahler.PathDistance.D1Comparison
public import Kahler.ClosedForm
import Kahler.RealDifferential

/-! # Smooth endpoint case of Darvas's lower bound

Darvas, arXiv:1409.2072v2, Theorem 5.5 and §1.2 (7), with χ(t) = |t|.
Use only the lower bound on smooth endpoints. The path length is given
by §1.1 (1)–(2), with the full exterior power and one fixed denominator.
-/
@[expose] public section
namespace Kahler.ComplexCover
open MeasureTheory
open scoped ContDiff Manifold

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [MeasurableSpace X]

/-- One constant for all smooth pairs, with neither endpoint normalized.
Only the Kähler form occurs in the statement of the external estimate. -/
def Form.DarvasComparison [TopologicalSpace X] {a : ComplexCover ι κ X} (G : a.Form) : Prop :=
  CompactSpace X → ConnectedSpace X → T2Space X → BorelSpace X → Finite κ →
  0 < Fintype.card ι → G.IsKahler →
  letI := a.realAtlas
  ∃ C : ℝ, 1 < C ∧ ∀ f g : X → ℝ,
    ContMDiff 𝓘(ℝ,ι → ℂ) 𝓘(ℝ) ∞ f → ContMDiff 𝓘(ℝ,ι → ℂ) 𝓘(ℝ) ∞ g →
    G.positivePerturbation f → G.positivePerturbation g →
    G.tangentL1 f (g - f) + G.tangentL1 g (g - f) ≤ C * G.distanceL1 f g

variable [MetricSpace X] [CompactSpace X] [ConnectedSpace X] [BorelSpace X]
  {a : ComplexCover ι κ X} {b : a.Potential}

/-- Check all geometric hypotheses before descending to the probability
normalization, for any fixed coordinate Haar unit. -/
theorem Form.DarvasComparison.lower (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
    (ref : (Form.metric b).DarvasComparison) (hn : 0 < Fintype.card ι) (hb : b.Smooth) :
    External.DarvasLower b ν := by
  let := a.realAtlas
  obtain ⟨C,hC,bound⟩ := ref inferInstance inferInstance inferInstance
    inferInstance inferInstance hn
    (Form.locallyKahler_metric hb).isKahler
  refine ⟨C,hC,?_⟩
  intro u v f g p q sf sg
  have diff : Continuous (g - f) :=
    (a.continuous_test q.twice).sub (a.continuous_test p.twice)
  have est := bound f g (contMDiff_of_charts sf) (contMDiff_of_charts sg)
    (b.admissible_iff.mp ⟨u,p⟩).2 (b.admissible_iff.mp ⟨v,q⟩).2
  rw [p.tangentL1_eq ν diff, q.tangentL1_eq ν diff, b.distanceL1_eq_smoothDistance ν] at est
  simpa only [Pi.sub_apply, abs_sub_comm (g _) (f _)] using est

end Kahler.ComplexCover
