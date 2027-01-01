module

public import Kahler.WeakInteriorPath
public import Kahler.TracePath
public import Kahler.Sobolev.MorreyWeakPath
import Kahler.Sobolev.MorreyDimension

/-! # The complex trace equation on Sobolev slices

The local equation uses the real weak Hessian in the principal symbol.
This avoids interpreting the totalized pointwise second derivative at
points of non-differentiability. The scalar representative is selected
by continuity, independently of the equation.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Set MatrixCalculus Schauder
open scoped Matrix.Norms.Operator ComplexOrder ENNReal

namespace ComplexHessian
open ComplexCoordinates
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "W" => (ι → ℂ)
local notation "Mat" => Matrix ι ι ℂ
variable {q : ℝ≥0∞} {Ω : Set (ι → ℂ)}

/-- On every relatively compact open subset of Ω, a strong solution of
the non-divergence form trace equation, with no specified boundary data. -/
def SolvesTraceLocally (ν : Measure W) (Ω : Set W) (q : ℝ≥0∞)
    (g : W → Mat) (u f : W → ℝ) : Prop :=
  ∀ U, IsOpen U → IsCompact (closure U) → closure U ⊆ Ω →
    SolvesW2pOn ν U q (fun y => principalSymbol (g y)) u f

theorem SolvesTraceLocally.of_classical {ν : Measure W} [ν.IsAddHaarMeasure]
    {g : W → Mat} {u f : W → ℝ}
    (reg : ∀ y ∈ Ω, ContDiffAt ℝ 2 u y)
    (eq : ∀ y ∈ Ω, relativeReal (g y) (gram X Y (PotentialChart.complexify u) y) = f y) :
    SolvesTraceLocally ν Ω q g u f := by
  intro U op ck sub
  refine SolvesW2pOn.of_classical op ck (fun y hy => reg y (sub hy)) ?_
  intro y hy
  have mem := sub (subset_closure hy)
  rw [principalSymbol_apply, ← gram_eq_fromRealSecond (reg y mem)]
  exact eq y mem

/-- Uniformity is needed for the interior estimate on smooth functions,
not for the W²ᵖ norms of the given solutions. -/
theorem continuousW2pOn_of_strong_trace [Fact (1 ≤ q)]
    (ref : UniformRealInteriorLp (2 * Fintype.card ι) q.toReal)
    (hn : 0 < Fintype.card ι) (hq : 1 < q) (ht : q ≠ ∞)
    (ν : Measure W) [ν.IsAddHaarMeasure] {I : Set ℝ} (hI : IsCompact I)
    {U : Set W} (ho : IsOpen U) (hc : IsCompact (closure U))
    (op : IsOpen Ω) (sub : closure U ⊆ Ω)
    {g : ℝ → W → Mat} {u f : ℝ → W → ℝ}
    (cg : ContinuousOn (Function.uncurry g) (I ×ˢ Ω))
    (pos : ∀ t ∈ I, ∀ y ∈ Ω, (g t y).PosDef)
    (cu : ContinuousOn (Function.uncurry u) (I ×ˢ Ω))
    (cf : ContinuousOn (Function.uncurry f) (I ×ˢ Ω))
    (sol : ∀ t ∈ I, SolvesTraceLocally ν Ω q (g t) (u t) (f t)) :
    ContinuousW2pOn ν U q I u := by
  obtain ⟨V,ov,inc,inside,compact⟩ := exists_open_between_and_isCompact_closure hc op sub
  obtain ⟨D,od,vd,dΩ,cd⟩ := exists_open_between_and_isCompact_closure compact op inside
  have hp : 1 < q.toReal := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_strict_mono ht hq
  have c := cg.mono (prod_mono_right inside)
  have h : ∀ z ∈ I ×ˢ closure V, (g z.1 z.2).PosDef :=
    fun z hz => pos _ hz.1 _ (inside hz.2)
  obtain ⟨C,_,cap⟩ := uniform_interiorMoment ref hn hp ν hI ho hc ov compact inc c h
  exact continuousW2pOn_of_strong (A := fun t y => principalSymbol (g t y))
    ht hc ov compact inc od vd (continuousOn_principalSymbol c h)
    (cu.mono (prod_mono_right inside)) (cf.mono (prod_mono_right inside))
    (fun t h => sol t h D od cd dΩ) cap

end ComplexHessian

/-- Recover the actual differential on the compact set, including at
points in a null set. The limiting Morrey exponent is allowed. -/
theorem firstPath_of_local_strong {n : ℕ} {ν : Measure (Fin n → ℂ)} [ν.IsAddHaarMeasure]
    {q : ℝ≥0∞} [Fact (1 ≤ q)] {α : ℝ} {I : Set ℝ}
    {Ω K : Set (Fin n → ℂ)} {f : ℝ → (Fin n → ℂ) → ℝ}
    (op : IsOpen Ω) (hk : IsCompact K) (sub : K ⊆ Ω)
    (reg : ∀ t ∈ I, ContinuousOn (f t) Ω) (hn : 0 < n) (ht : q ≠ ∞)
    (ha : 0 < α) (gap : α ≤ 1 - 2 * (n : ℝ) / q.toReal)
    (loc : ∀ U, IsOpen U → IsCompact (closure U) → closure U ⊆ Ω →
      ContinuousW2pOn ν U q I f) :
    Little.FirstPath α K (fun t : I => f t) ∧
      ∀ t : I, ∀ x ∈ K, DifferentiableAt ℝ (f t) x := by
  obtain ⟨U,ho,inc,inside,hc⟩ := exists_open_between_and_isCompact_closure hk op sub
  have hp := ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne' ht
  have lt := gap.trans_lt (sub_lt_self 1 (div_pos (by positivity) hp))
  exact (loc U ho hc inside).firstPath_and_differentiable ho hk inc
    (fun t h => (reg t h).mono (subset_closure.trans inside)) ht ha lt
    (by rw [ComplexCover.morrey_exponent]; exact gap)

end Kahler
