module

public import Kahler.Sobolev.MorreyFirstPath
public import Kahler.WeakTracePath
public import Kahler.RelativeDensityPath
public import PCF.CkAlphaEstimate.LocalSystem

/-! # The pressure step in Chen–Zheng, Proposition 5.36

The global statements use the pressure in (3.6) and (5.1), followed
by the signed, adjusted pressure on a chart. No positive spatial
Hölder exponent is assumed for the data. On the cover it suffices to
solve the trace equation with weak derivatives almost everywhere in
space at each time. The compact time set may contain endpoints.
-/
@[expose] public section
namespace PCF.ParabolicTheory
open Kahler MatrixCalculus ComplexHessian Schauder MeasureTheory Set
open scoped Matrix.Norms.Operator ComplexOrder ENNReal

variable {n : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)] {I : Set ℝ} {m : ℝ}
local notation "W" => (Fin n → ℂ)

section Cover
variable {κ M : Type*} [TopologicalSpace M] {a : ComplexCover (Fin n) κ M}
  {φ P v : ℝ → M → ℝ}

variable (b : a.Potential)
    (ref : UniformRealInteriorLp (2*n) q.toReal) (hn : 0 < n) (hq : 1 < q) (ht : q ≠ ∞)
    (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure] (hI : IsCompact I)
    (reg : ∀ t ∈ I, a.Twice (φ t))
    (ch : ∀ i, ContinuousOn (fun z : ℝ × (Fin n → ℂ) => a.hessian (φ z.1) i z.2)
      (I ×ˢ (a.e i).source))
    (pos : ∀ t ∈ I, ∀ i y, y ∈ (a.e i).source →
      (b.metric i y + a.hessian (φ t) i y).PosDef)
    (cv : ContinuousOn (Function.uncurry v) (I ×ˢ univ))
    (vel : ∀ t ∈ I, ∀ x, v t x = b.relativeDensity (φ t) x - P t x)
    (strong : ∀ t ∈ I, ∀ i, SolvesTraceLocally ν (a.e i).source q
      (fun y => b.metric i y + a.hessian (φ t) i y) (P t ∘ a.e i)
      (fun y => relativeReal (b.metric i y + a.hessian (φ t) i y) (b.chartRicci i y) - m))
    (pressure : ∀ t ∈ I, a.Twice (P t))
    (poisson : ∀ t ∈ I, ∀ i y, y ∈ (a.e i).source →
      let G := b.metric i y + a.hessian (φ t) i y
      relativeReal G (a.hessian (P t) i y) = relativeReal G (b.chartRicci i y) - m)

include reg ch pos cv vel

/-- Continuity of the pressure in the velocity gauge needs no elliptic estimate. -/
theorem pressure_continuous_chart (i : κ) :
    ContinuousOn (Function.uncurry fun t => P t ∘ a.e i) (I ×ˢ (a.e i).source) := by
  let S := I ×ˢ (a.e i).source
  have speed : ContinuousOn (fun z : ℝ × W => v z.1 (a.e i z.2)) S :=
    cv.comp (continuousOn_fst.prodMk ((a.e i).continuousOn.comp
      (continuousOn_snd (s := S)) (fun _ hz => hz.2))) (fun _ hz => ⟨hz.1,mem_univ _⟩)
  refine ((b.continuousOn_relativeDensity_chart reg pos (ch i)).sub speed).congr fun z hz => ?_
  change P z.1 (a.e i z.2) = b.relativeDensity (φ z.1) (a.e i z.2) - v z.1 (a.e i z.2)
  rw [vel _ hz.1, sub_sub_cancel]

include ref hn hq ht hI
include strong in
/-- Here v is the continuous velocity in (5.1). The identity v = F - P
fixes the spatial constant separately at each time. Consequently no
choice of point, differentiability of P in time or integral normalization
is needed for this estimate. -/
theorem pressure_w2p_of_strong :
    a.ContinuousChartW2pOn ν q I P := by
  intro i U ho hc sub
  let S := I ×ˢ (a.e i).source
  let g (t : ℝ) (y : W) := b.metric i y + a.hessian (φ t) i y
  have cg : ContinuousOn (Function.uncurry g) S := b.continuousOn_metric_add_hessian (ch i)
  have ric : ContinuousOn (fun z : ℝ × W => b.chartRicci i z.2) S :=
    (b.continuous_chartRicci i).comp (continuousOn_snd (s := S)) (fun _ hz => hz.2)
  have tr := continuousOn_relativeReal cg ric (fun z hz => pos _ hz.1 i _ hz.2)
  have cp := pressure_continuous_chart b reg ch pos cv vel i
  exact continuousW2pOn_of_strong_trace
    (f := fun t y => relativeReal (g t y) (b.chartRicci i y) - m)
    (by simpa using ref) (by simpa using hn) hq ht ν hI ho hc (a.e i).open_source sub cg
    (fun t h y hy => pos t h i y hy) cp (tr.sub continuousOn_const)
    (fun t h => strong t h i)

include strong in
/-- A single finite q above the real dimension suffices. The conclusion
includes the actual differential at every point of the compact set. -/
theorem pressure_first_of_strong {α : ℝ} (ha : 0 < α)
    (gap : α ≤ 1 - 2 * (n : ℝ) / q.toReal)
    (i : κ) {K : Set W} (hk : IsCompact K) (sub : K ⊆ (a.e i).source) :
    Little.FirstPath α K (fun t : I => P t ∘ a.e i) ∧
      ∀ t : I, ∀ y ∈ K, DifferentiableAt ℝ (P t ∘ a.e i) y := by
  have cp := pressure_continuous_chart b reg ch pos cv vel i
  exact firstPath_of_local_strong (a.e i).open_source hk sub
    (fun t h => cp.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hx => ⟨h,hx⟩))
    hn ht ha gap (pressure_w2p_of_strong b ref hn hq ht ν hI reg ch pos cv vel strong i)

include pressure poisson

/-- The classical hypotheses imply the local strong equation with the
same exponent, measure and normalization. -/
theorem pressure_w2p_of_velocity :
    a.ContinuousChartW2pOn ν q I P := by
  refine pressure_w2p_of_strong b ref hn hq ht ν hI reg ch pos cv vel (m := m) ?_
  intro t h i
  exact SolvesTraceLocally.of_classical
    (fun _ hy => (pressure t h i).contDiffAt ((a.e i).open_source.mem_nhds hy))
    (fun y hy => poisson t h i y hy)

/-- In the original pressure gauge, both the scalar and the full
spatial derivative depend continuously on time in the Hölder norm.
The coordinate measure is internal to the proof. -/
theorem pressure_first_of_velocity {α : ℝ} (ha : 0 < α)
    (gap : α ≤ 1 - 2 * (n : ℝ) / q.toReal)
    (i : κ) {K : Set W} (hk : IsCompact K) (sub : K ⊆ (a.e i).source) :
    Little.FirstPath α K (fun t : I => P t ∘ a.e i) :=
  (pressure_w2p_of_velocity b ref hn hq ht volume hI reg ch pos cv vel pressure poisson).firstPath
    pressure hn ht ha gap i hk sub

end Cover

namespace Higher

/-- A spatial pressure equation on each slice. The time interval and
the exponent are fixed before the slice. Its only derivatives are weak. -/
def PressureOn (ν : Measure (Point n)) (q : ℝ≥0∞) (Ω : Set (Point n))
    (I : Set ℝ) (m : ℝ) (u p : ℝ → Scalar n) : Prop :=
  ∀ t ∈ I, SolvesTraceLocally ν Ω q (metric (u t)) (p t) (fun _ => m)

variable {R : Range n} {Ω : Set (Point n)} {u p : ℝ → Scalar n}
  {ν : Measure (Point n)} [ν.IsAddHaarMeasure]

omit [Fact (1 ≤ q)] in
theorem Classical.pressureOn (h : Classical R Ω I m u p) :
    PressureOn ν q Ω I m u p :=
  fun t ht => SolvesTraceLocally.of_classical (h.pressure t ht) (h.poisson t ht)

theorem SpatialFamily.pressure_w2p (h : SpatialFamily R Ω I u p)
    (sol : PressureOn ν q Ω I m u p)
    (ref : UniformRealInteriorLp (2*n) q.toReal) (hn : 0 < n) (hq : 1 < q) (ht : q ≠ ∞)
    {J : Set ℝ} (hj : IsCompact J) (ji : J ⊆ I)
    {U : Set (Point n)} (ho : IsOpen U) (hc : IsCompact (closure U))
    (op : IsOpen Ω) (sub : closure U ⊆ Ω) : ContinuousW2pOn ν U q J p :=
  continuousW2pOn_of_strong_trace (g := fun t => metric (u t)) (f := fun _ _ => m)
    (by simpa using ref) (by simpa using hn) hq ht ν hj ho hc op sub
    (h.coefficients.mono (prod_mono_left ji)) (fun t ht => (h.slice t (ji ht)).pos)
    (h.source.mono (prod_mono_left ji)) continuousOn_const (fun t ht => sol t (ji ht))

end Higher

/-- The shifted pressure p has trace m. Its time-dependent additive
constant is already controlled by the continuity field of Classical.
Only the elliptic part of the local system is used. -/
theorem Higher.Classical.pressure_w2p {R : Higher.Range n} {Ω U : Set W}
    {u p : ℝ → W → ℝ} (h : Higher.Classical R Ω I m u p)
    (ref : UniformRealInteriorLp (2*n) q.toReal) (hn : 0 < n) (hq : 1 < q) (ht : q ≠ ∞)
    (ν : Measure W) [ν.IsAddHaarMeasure] {J : Set ℝ} (hj : IsCompact J) (ji : J ⊆ I)
    (ho : IsOpen U) (hc : IsCompact (closure U)) (op : IsOpen Ω) (sub : closure U ⊆ Ω) :
    ContinuousW2pOn ν U q J p := by
  exact continuousW2pOn_of_trace (g := fun t => Higher.metric (u t)) (f := fun _ _ => m)
    (by simpa using ref) (by simpa using hn) hq ht ν hj ho hc op sub
    (h.coefficients.mono (prod_mono_left ji)) (fun t ht => (h.slice t (ji ht)).pos)
    (h.source.mono (prod_mono_left ji)) continuousOn_const
    (fun t ht => h.pressure t (ji ht)) (fun t ht => h.poisson t (ji ht))

end PCF.ParabolicTheory
