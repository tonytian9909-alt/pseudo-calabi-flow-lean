module

public import Kahler.InteriorFamily
public import Kahler.InteriorPath
import Kahler.FrameContinuity
import Kahler.MatrixInverse

/-! # Sobolev continuity for a complex trace equation

Only spatial C² regularity is used for each solution. Positivity
and joint continuity suffice for the coefficients. The right hand
side may be a relative trace of a fixed tensor or a general function.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Set MatrixCalculus Schauder
open scoped Matrix.Norms.Operator ComplexOrder ENNReal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "W" => (ι → ℂ)
local notation "Mat" => Matrix ι ι ℂ

theorem MatrixCalculus.continuousOn_relativeReal {Y : Type*} [TopologicalSpace Y]
    {S : Set Y} {G B : Y → Mat} (hg : ContinuousOn G S) (hb : ContinuousOn B S)
    (pos : ∀ z ∈ S, (G z).PosDef) :
    ContinuousOn (fun z => relativeReal (G z) (B z)) S := by
  have inv : ContinuousOn (fun z => (G z)⁻¹) S := fun z hz =>
    (contDiff_inv (g := id) (n := 1) contDiffAt_id
      (isUnit_iff_ne_zero.mpr (pos z hz).det_pos.ne')).continuousAt.comp_continuousWithinAt
        (f := G) (hg z hz)
  exact (Complex.continuous_re.comp (Matrix.traceLinearMap ι ℝ ℂ).toContinuousLinearMap.continuous
    ).comp_continuousOn (inv.mul hb)

namespace ComplexHessian
open ComplexCoordinates

/-- The path may include either endpoint. No derivatives in time,
spatial Hölder bounds, or common bounds on solution Hessians occur. -/
theorem continuousW2pOn_of_trace {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (ref : UniformRealInteriorLp (2 * Fintype.card ι) q.toReal)
    (hn : 0 < Fintype.card ι) (hq : 1 < q) (ht : q ≠ ∞)
    (ν : Measure W) [ν.IsAddHaarMeasure] {I : Set ℝ} (hI : IsCompact I)
    {U Ω : Set W} (ho : IsOpen U) (hc : IsCompact (closure U))
    (op : IsOpen Ω) (sub : closure U ⊆ Ω)
    {g : ℝ → W → Mat} {u f : ℝ → W → ℝ}
    (cg : ContinuousOn (Function.uncurry g) (I ×ˢ Ω))
    (pos : ∀ t ∈ I, ∀ y ∈ Ω, (g t y).PosDef)
    (cu : ContinuousOn (Function.uncurry u) (I ×ˢ Ω))
    (cf : ContinuousOn (Function.uncurry f) (I ×ˢ Ω))
    (reg : ∀ t ∈ I, ∀ y ∈ Ω, ContDiffAt ℝ 2 (u t) y)
    (eq : ∀ t ∈ I, ∀ y ∈ Ω, relativeReal (g t y)
      (gram X Y (PotentialChart.complexify (u t)) y) = f t y) :
    ContinuousW2pOn ν U q I u := by
  obtain ⟨V,ov,inc,inside,compact⟩ := exists_open_between_and_isCompact_closure hc op sub
  have hp : 1 < q.toReal := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_strict_mono ht hq
  have c := cg.mono (prod_mono_right inside)
  have h : ∀ z ∈ I ×ˢ closure V, (g z.1 z.2).PosDef :=
    fun z hz => pos _ hz.1 _ (inside hz.2)
  obtain ⟨C,_,cap⟩ := uniform_interiorMoment ref hn hp ν hI ho hc ov compact inc c h
  refine continuousW2pOn_of_interior hq ht ho hc ov compact inc
    (continuousOn_principalSymbol c h) (cu.mono (prod_mono_right inside))
    (cf.mono (prod_mono_right inside)) (fun t ht y hy => reg t ht y (inside hy)) ?_ cap
  intro t ht y hy
  have mem := inside (subset_closure hy)
  rw [principalSymbol_apply, ← gram_eq_fromRealSecond (reg t ht y mem)]
  exact eq t ht y mem

end ComplexHessian

namespace ComplexCover
variable {κ X : Type*} [TopologicalSpace X] {a : ComplexCover ι κ X}

/-- On each relatively compact chart domain use the same domain and
measure for the entire path. -/
def ContinuousChartW2pOn (a : ComplexCover ι κ X) (ν : Measure W)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (I : Set ℝ) (P : ℝ → X → ℝ) : Prop :=
  ∀ i U, IsOpen U → IsCompact (closure U) → closure U ⊆ (a.e i).source →
    ContinuousW2pOn ν U q I (fun t => P t ∘ a.e i)

omit [DecidableEq ι] in
theorem ContinuousChartW2pOn.slice {ν : Measure W} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {I : Set ℝ} {P : ℝ → X → ℝ} (h : a.ContinuousChartW2pOn ν q I P) {t : ℝ} (ht : t ∈ I) :
    a.ChartW2p ν q (P t) :=
  fun i U ho hc hi => (h i U ho hc hi).slice ht

end ComplexCover
end Kahler
