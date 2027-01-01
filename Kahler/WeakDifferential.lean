module

public import Kahler.WeakDirectional
public import Kahler.ChartTestDifferential

/-! # Distributional differentials in local L²

A single field of continuous linear forms represents every directional
derivative. A chart test can have arbitrary values outside the domain.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  {ν : Measure E} {U : Set E} {f f' : E → ℝ} {G G' : E → E →L[ℝ] ℝ}

def HasWeakDifferentialOn (ν : Measure E) (U : Set E) (f : E → ℝ) (G : E → E →L[ℝ] ℝ) : Prop :=
  ∀ v, HasWeakDirectionalOn ν U f (fun y => G y v) v

theorem HasWeakDifferentialOn.congr (h : HasWeakDifferentialOn ν U f G)
    (hf : f =ᵐ[ν.restrict U] f') (hg : G =ᵐ[ν.restrict U] G') :
    HasWeakDifferentialOn ν U f' G' :=
  fun v => (h v).congr hf (hg.mono fun _ eq => congrArg (fun L : E →L[ℝ] ℝ => L v) eq)

/-- Both the function and the full weak differential are square integrable. -/
def InW12On (ν : Measure E) (U : Set E) (f : E → ℝ) : Prop :=
  MemLp f 2 (ν.restrict U) ∧ ∃ G : E → E →L[ℝ] ℝ,
    MemLp G 2 (ν.restrict U) ∧ HasWeakDifferentialOn ν U f G

theorem isClosed_hasWeakDifferentialOn [OpensMeasurableSpace E]
    (ν : Measure E) [IsLocallyFiniteMeasure ν] (U : Set E) :
    IsClosed {z : Lp ℝ 2 (ν.restrict U) × Lp (E →L[ℝ] ℝ) 2 (ν.restrict U) |
      HasWeakDifferentialOn ν U z.1 z.2} := by
  simp only [HasWeakDifferentialOn, Set.ofPred_forall]
  refine isClosed_iInter fun v => ?_
  let L := ContinuousLinearMap.apply ℝ ℝ v
  let P := L.compLpL 2 (ν.restrict U)
  have eq (u : Lp (E →L[ℝ] ℝ) 2 (ν.restrict U)) :
      P u =ᵐ[ν.restrict U] fun y => u y v := L.coeFn_compLpL u
  convert (isClosed_hasWeakDirectionalOn ν U v).preimage
    (continuous_fst.prodMk (P.continuous.comp continuous_snd)) using 1
  ext z
  exact ⟨fun h => HasWeakDirectionalOn.congr h Filter.EventuallyEq.rfl (eq z.2).symm,
    fun h => HasWeakDirectionalOn.congr h Filter.EventuallyEq.rfl (eq z.2)⟩

namespace ComplexCover
variable {ι κ X : Type*} [Fintype ι] [TopologicalSpace X]

/-- Local Sobolev condition in every chart. On a compact manifold
finitely many such relatively compact subdomains cover the base. -/
def ChartW12 (a : ComplexCover ι κ X) (ν : Measure (ι → ℂ)) (f : X → ℝ) : Prop :=
  ∀ (i : κ) (U : Set (ι → ℂ)), IsOpen U → IsCompact (closure U) →
    closure U ⊆ (a.e i).source → InW12On ν U (f ∘ a.e i)

end ComplexCover
end Kahler
