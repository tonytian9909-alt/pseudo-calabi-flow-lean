module

public import Kahler.InteriorClassical
public import Kahler.Sobolev.MorreyContinuous
public import Kahler.SpatialFirstPath
public import Kahler.TracePath
public import Kahler.Sobolev.MorreyDimension
public import Kahler.CoverResolvent

/-! # From strong Sobolev paths to first-order spatial Hölder paths

The same first-order estimate is used for the scalar and its differential.
They share the middle Lᵖ path. No differentiability in time is needed.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Set Morrey
open scoped ENNReal

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {α : ℝ} {I : Set ℝ}

/-- A continuous W²ᵖ path with C² slices has a continuous interior
C¹ᵅ restriction. The two fields represent the actual value and derivative. -/
theorem ContinuousW2pOn.firstPath {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
    {ν : Measure W} [ν.IsAddHaarMeasure] {U K : Set W} {f : ℝ → W → ℝ}
    (h : ContinuousW2pOn ν U p I f) (ho : IsOpen U) (hk : IsCompact K) (sub : K ⊆ U)
    (reg : ∀ t ∈ I, ContDiffOn ℝ 2 (f t) U)
    (ht : p ≠ ∞) (ha : 0 < α) (lt : α < 1) (gap : α ≤ exponent W p.toReal) :
    Little.FirstPath α K (fun t : I => f t) := by
  let : CompactSpace ↥K := isCompact_iff_compactSpace.mp hk
  obtain ⟨v,g,d,cv,cg,cd,rep⟩ := h.classical_of_contDiffOn ho reg
  obtain ⟨u,cu,eu⟩ := continuous_field_of_lp (f := fun t : I => f t) hk ho sub ht ha lt gap
    (fun t => (reg t t.property).of_le (by norm_num)) cv cg
    (fun t => (rep t).1) (fun t => (rep t).2.1)
  obtain ⟨w,cw,ew⟩ := continuous_field_of_lp (f := fun t : I => fderiv ℝ (f t))
    hk ho sub ht ha lt gap (fun t => (reg t t.property).fderiv_of_isOpen ho (by norm_num))
    cg cd (fun t => (rep t).2.1) (fun t => (rep t).2.2)
  exact ⟨u,w,cu,cw,fun t x => ⟨eu t x,ew t x⟩⟩

/-- Morrey on an arbitrary compact subset of a complex chart.
Use the real dimension to determine the admissible exponents. -/
theorem firstPath_of_local_w2p {n : ℕ} {ν : Measure (Fin n → ℂ)} [ν.IsAddHaarMeasure]
    {Ω K : Set (Fin n → ℂ)} {f : ℝ → (Fin n → ℂ) → ℝ}
    (op : IsOpen Ω) (hk : IsCompact K) (sub : K ⊆ Ω)
    (reg : ∀ t ∈ I, ContDiffOn ℝ 2 (f t) Ω) (hn : 0 < n) (ht : p ≠ ∞)
    (ha : 0 < α) (gap : α ≤ 1 - 2 * (n : ℝ) / p.toReal)
    (loc : ∀ U, IsOpen U → IsCompact (closure U) → closure U ⊆ Ω →
      ContinuousW2pOn ν U p I f) :
    Little.FirstPath α K (fun t : I => f t) := by
  obtain ⟨U,ho,inc,inside,hc⟩ := exists_open_between_and_isCompact_closure hk op sub
  have hp := ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' ht
  have lt := gap.trans_lt (sub_lt_self 1 (div_pos (by positivity) hp))
  exact (loc U ho hc inside).firstPath ho hk inc
    (fun t h => (reg t h).mono (subset_closure.trans inside)) ht ha lt
    (by rw [ComplexCover.morrey_exponent]; exact gap)

namespace ComplexCover
variable {n : ℕ} {κ X : Type*} [TopologicalSpace X]
  {a : ComplexCover (Fin n) κ X} {P : ℝ → X → ℝ}
local notation "W" => (Fin n → ℂ)

/-- Restrict to an arbitrary compact part of a chart. The coordinate
domain containing this compact set need not be convex or bounded. -/
theorem ContinuousChartW2pOn.firstPath {ν : Measure W} [ν.IsAddHaarMeasure]
    (h : a.ContinuousChartW2pOn ν p I P) (reg : ∀ t ∈ I, a.Twice (P t))
    (hn : 0 < n) (ht : p ≠ ∞) (ha : 0 < α) (gap : α ≤ 1 - 2 * (n : ℝ) / p.toReal)
    (i : κ) {K : Set W} (hk : IsCompact K) (sub : K ⊆ (a.e i).source) :
    Little.FirstPath α K (fun t : I => P t ∘ a.e i) := by
  exact firstPath_of_local_w2p (a.e i).open_source hk sub (fun t ht => reg t ht i)
    hn ht ha gap (h i)

end ComplexCover
end Kahler
