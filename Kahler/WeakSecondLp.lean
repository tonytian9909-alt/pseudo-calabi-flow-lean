module

public import Kahler.WeakSecondUnique
import Kahler.LpPairing

/-! # Closed graphs and uniqueness of local Lᵖ derivatives

Each scalar test pairs a fixed component with a compactly supported
function in the conjugate space. This also works at p = 1 and p = ∞,
without requiring the whole chart domain to have finite volume.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Set
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- One covector field is both the weak differential of f and the
field differentiated to obtain the full ordered bilinear Hessian. -/
def InW2pOn (ν : Measure E) (U : Set E) (p : ℝ≥0∞) (f : E → ℝ) : Prop :=
  MemLp f p (ν.restrict U) ∧ ∃ G : E → E →L[ℝ] ℝ,
    MemLp G p (ν.restrict U) ∧ HasWeakDifferentialOn ν U f G ∧
    ∃ B : E → E →L[ℝ] E →L[ℝ] ℝ, MemLp B p (ν.restrict U) ∧ HasWeakSecondOn ν U G B

namespace ComplexCover
variable {ι κ X : Type*} [Fintype ι] [TopologicalSpace X]

def ChartW2p (a : ComplexCover ι κ X) (ν : Measure (ι → ℂ)) (p : ℝ≥0∞) (f : X → ℝ) : Prop :=
  ∀ (i : κ) (U : Set (ι → ℂ)), IsOpen U → IsCompact (closure U) →
    closure U ⊆ (a.e i).source → InW2pOn ν U p (f ∘ a.e i)

end ComplexCover

/-- The differentiation direction w occupies the first slot. -/
private noncomputable def secondComponent (w v : E) : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ v).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) w)

section Closed
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem continuous_test_component {μ : Measure E} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (L : V →L[ℝ] ℝ) {ψ : E → ℝ} (h : MemLp ψ p.conjExponent μ) :
    Continuous (fun f : Lp V p μ => ∫ y, L (f y) * ψ y ∂μ) := by
  let q := p.conjExponent
  let : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  have cont : Continuous (fun f : Lp V p μ =>
      realLpPairing μ p q (L.compLpL p μ f) (h.toLp ψ)) :=
    ((realLpPairing μ p q).continuous.comp (L.compLpL p μ).continuous).clm_apply continuous_const
  refine cont.congr fun f => ?_
  rw [realLpPairing_apply]
  exact integral_congr_ae ((L.coeFn_compLpL f).mul h.coeFn_toLp)

variable [OpensMeasurableSpace E] (ν : Measure E) [IsLocallyFiniteMeasure ν] (U : Set E)
  (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- The same scalar testing argument applies at both derivative orders. -/
private theorem isClosed_weak_component (v : E) (L : V →L[ℝ] ℝ) (M : W →L[ℝ] ℝ) :
    IsClosed {z : Lp V p (ν.restrict U) × Lp W p (ν.restrict U) |
      HasWeakDirectionalOn ν U (fun y => L (z.1 y)) (fun y => M (z.2 y)) v} := by
  simp only [HasWeakDirectionalOn, Set.ofPred_forall]
  refine isClosed_iInter fun ψ => isClosed_iInter fun smooth =>
    isClosed_iInter fun compact => isClosed_iInter fun _ => ?_
  have test : MemLp ψ p.conjExponent (ν.restrict U) :=
    smooth.continuous.memLp_of_hasCompactSupport compact
  have deriv : MemLp (fun y => fderiv ℝ ψ y v) p.conjExponent (ν.restrict U) :=
    ((smooth.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (compact.fderiv_apply ℝ v)
  exact isClosed_eq ((continuous_test_component p M test).comp continuous_snd)
    ((continuous_test_component p L deriv).comp continuous_fst).neg

theorem isClosed_hasWeakDifferentialOn_lp :
    IsClosed {z : Lp ℝ p (ν.restrict U) × Lp (E →L[ℝ] ℝ) p (ν.restrict U) |
      HasWeakDifferentialOn ν U z.1 z.2} := by
  simp only [HasWeakDifferentialOn, Set.ofPred_forall]
  exact isClosed_iInter fun v => isClosed_weak_component ν U p v
    (ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.apply ℝ ℝ v)

theorem isClosed_hasWeakSecondOn_lp :
    IsClosed {z : Lp (E →L[ℝ] ℝ) p (ν.restrict U) × Lp (E →L[ℝ] E →L[ℝ] ℝ) p (ν.restrict U) |
      HasWeakSecondOn ν U z.1 z.2} := by
  simp only [HasWeakSecondOn, HasWeakDifferentialOn, Set.ofPred_forall]
  refine isClosed_iInter fun v => isClosed_iInter fun w => ?_
  let : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  let : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  exact isClosed_weak_component ν U p w (ContinuousLinearMap.apply ℝ ℝ v) (secondComponent w v)

end Closed

section Unique
variable [FiniteDimensional ℝ E] [BorelSpace E] {ν : Measure E} [IsLocallyFiniteMeasure ν]
  {U : Set E} {p : ℝ≥0∞} [Fact (1 ≤ p)] {f : E → ℝ} {G G' : E → E →L[ℝ] ℝ}
  {B B' : E → E →L[ℝ] E →L[ℝ] ℝ}

omit [BorelSpace E] [IsLocallyFiniteMeasure ν] in
private theorem ae_eq_clm_of_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {D D' : E → E →L[ℝ] V} (h : ∀ v, ∀ᵐ y ∂ν, D y v = D' y v) :
    D =ᵐ[ν] D' := by
  let e := Module.finBasis ℝ E
  filter_upwards [ae_all_iff.mpr fun i => h (e i)] with y hy
  exact ContinuousLinearMap.coe_injective (e.ext hy)

theorem HasWeakDifferentialOn.ae_eq_lp (h : HasWeakDifferentialOn ν U f G) (op : IsOpen U)
    (h' : HasWeakDifferentialOn ν U f G')
    (m : MemLp G p (ν.restrict U)) (m' : MemLp G' p (ν.restrict U)) :
    G =ᵐ[ν.restrict U] G' := by
  refine ae_eq_clm_of_apply fun v => ?_
  let L := ContinuousLinearMap.apply ℝ ℝ v
  exact (h v).ae_eq op (h' v) ((L.comp_memLp' m).locallyIntegrable (Fact.out : 1 ≤ p))
    ((L.comp_memLp' m').locallyIntegrable (Fact.out : 1 ≤ p))

theorem HasWeakSecondOn.ae_eq_lp (h : HasWeakSecondOn ν U G B) (op : IsOpen U)
    (h' : HasWeakSecondOn ν U G B')
    (m : MemLp B p (ν.restrict U)) (m' : MemLp B' p (ν.restrict U)) :
    B =ᵐ[ν.restrict U] B' := by
  refine ae_eq_clm_of_apply fun w =>
    ae_eq_clm_of_apply (D := fun y => B y w) (D' := fun y => B' y w) fun v => ?_
  let : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  let : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  exact (h v w).ae_eq op (h' v w)
    (((secondComponent w v).comp_memLp' m).locallyIntegrable (Fact.out : 1 ≤ p))
    (((secondComponent w v).comp_memLp' m').locallyIntegrable (Fact.out : 1 ≤ p))

end Unique
end Kahler
