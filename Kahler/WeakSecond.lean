module

public import Kahler.WeakDifferential

/-! # Weak second derivatives in local L²

The first argument of B is the differentiation direction. Pairing the
covector G with a fixed vector v therefore tests the second argument of
B. The closed graph argument does not assume symmetry or a choice of basis.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  {ν : Measure E} {U : Set E} {G G' : E → E →L[ℝ] ℝ}
  {B B' : E → E →L[ℝ] E →L[ℝ] ℝ}

def HasWeakSecondOn (ν : Measure E) (U : Set E) (G : E → E →L[ℝ] ℝ)
    (B : E → E →L[ℝ] E →L[ℝ] ℝ) : Prop :=
  ∀ v : E, HasWeakDifferentialOn ν U (fun y => G y v) (fun y => (B y).flip v)

theorem HasWeakSecondOn.congr (h : HasWeakSecondOn ν U G B)
    (hg : G =ᵐ[ν.restrict U] G') (hb : B =ᵐ[ν.restrict U] B') :
    HasWeakSecondOn ν U G' B' :=
  fun v => (h v).congr (hg.mono fun _ eq => congrArg (fun L : E →L[ℝ] ℝ => L v) eq)
    (hb.mono fun _ eq => congrArg (fun D : E →L[ℝ] E →L[ℝ] ℝ => D.flip v) eq)

/-- Both evaluations are bounded on L², so closedness for scalar
differentials passes to the derivative of the full covector field. -/
theorem isClosed_hasWeakSecondOn [OpensMeasurableSpace E]
    (ν : Measure E) [IsLocallyFiniteMeasure ν] (U : Set E) :
    IsClosed {z : Lp (E →L[ℝ] ℝ) 2 (ν.restrict U) × Lp (E →L[ℝ] E →L[ℝ] ℝ) 2 (ν.restrict U) |
      HasWeakSecondOn ν U z.1 z.2} := by
  simp only [HasWeakSecondOn, Set.ofPred_forall]
  refine isClosed_iInter fun v => ?_
  let L := ContinuousLinearMap.apply ℝ ℝ v
  let : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  let : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  let D : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
    ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) ℝ L
  let P := L.compLpL 2 (ν.restrict U)
  let Q := D.compLpL 2 (ν.restrict U)
  have hp (g : Lp (E →L[ℝ] ℝ) 2 (ν.restrict U)) :
      P g =ᵐ[ν.restrict U] fun y => g y v := L.coeFn_compLpL g
  have hq (b : Lp (E →L[ℝ] E →L[ℝ] ℝ) 2 (ν.restrict U)) :
      Q b =ᵐ[ν.restrict U] fun y => (b y).flip v :=
    D.coeFn_compLpL b
  convert (isClosed_hasWeakDifferentialOn ν U).preimage
    ((P.continuous.comp continuous_fst).prodMk (Q.continuous.comp continuous_snd)) using 1
  ext z
  exact ⟨fun h => HasWeakDifferentialOn.congr h (hp z.1).symm (hq z.2).symm,
    fun h => HasWeakDifferentialOn.congr h (hp z.1) (hq z.2)⟩

theorem hasWeakSecondOn_of_c1 [FiniteDimensional ℝ E] [BorelSpace E]
    (ν : Measure E) [ν.IsAddHaarMeasure] (op : IsOpen U) (reg : ContDiffOn ℝ 1 G U) :
    HasWeakSecondOn ν U G (fderiv ℝ G) := by
  intro v
  let L := ContinuousLinearMap.apply ℝ ℝ v
  have h : HasWeakDifferentialOn ν U (L ∘ G) (fderiv ℝ (L ∘ G)) :=
    hasWeakDirectionalOn_of_c1 ν op (L.contDiff.comp_contDiffOn reg)
  apply h.congr Filter.EventuallyEq.rfl
  filter_upwards [ae_restrict_mem op.measurableSet] with y hy
  exact (L.hasFDerivAt.comp y
    ((reg.contDiffAt (op.mem_nhds hy)).differentiableAt one_ne_zero).hasFDerivAt).fderiv

/-- The same covector field represents the weak derivative of f and
has the weak derivative B. All three representatives belong to L². -/
def InW22On (ν : Measure E) (U : Set E) (f : E → ℝ) : Prop :=
  MemLp f 2 (ν.restrict U) ∧ ∃ G : E → E →L[ℝ] ℝ,
    MemLp G 2 (ν.restrict U) ∧ HasWeakDifferentialOn ν U f G ∧
    ∃ B : E → E →L[ℝ] E →L[ℝ] ℝ, MemLp B 2 (ν.restrict U) ∧ HasWeakSecondOn ν U G B

theorem InW22On.inW12On {f : E → ℝ} (h : InW22On ν U f) : InW12On ν U f := by
  obtain ⟨hf,G,hg,dg,_⟩ := h
  exact ⟨hf,G,hg,dg⟩

namespace ComplexCover
variable {ι κ X : Type*} [Fintype ι] [TopologicalSpace X]

def ChartW22 (a : ComplexCover ι κ X) (ν : Measure (ι → ℂ)) (f : X → ℝ) : Prop :=
  ∀ (i : κ) (U : Set (ι → ℂ)), IsOpen U → IsCompact (closure U) →
    closure U ⊆ (a.e i).source → InW22On ν U (f ∘ a.e i)

theorem ChartW22.chartW12 {a : ComplexCover ι κ X} {ν : Measure (ι → ℂ)} {f : X → ℝ}
    (h : a.ChartW22 ν f) : a.ChartW12 ν f :=
  fun i U op hd sub => (h i U op hd sub).inW12On

end ComplexCover
end Kahler
