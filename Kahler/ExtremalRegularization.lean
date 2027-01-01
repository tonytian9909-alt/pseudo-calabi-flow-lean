module

public import Kahler.CapacityAffine
public import Kahler.Pluripotential.PSHDecreasing
import Kahler.SublevelComponent
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith

/-! # Local smooth majorants of negative plurisubharmonic functions

Select one member of a decreasing approximation on a compact
neighborhood of both prescribed sets. Pointwise convergence suffices
because the strict sublevels form increasing open covers. The limiting
potential need not be continuous.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Set Filter
open scoped ContDiff Topology

/-- If each point of a compact set eventually lies below a threshold
for a decreasing sequence, one index works for the whole set. The
monotonicity and continuity are only required on that compact set. -/
theorem eventually_lt_on_compact_of_antitone {X : Type*} [TopologicalSpace X] {K : Set X}
    {f : ℕ → X → ℝ} {a : ℝ} (ck : IsCompact K) (cf : ∀ n, ContinuousOn (f n) K)
    (dec : ∀ x ∈ K, Antitone (fun j => f j x)) (hit : ∀ x ∈ K, ∃ n, f n x < a) :
    ∀ᶠ n in atTop, ∀ x ∈ K, f n x < a := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp ck
  let D (n : ℕ) := {x : K | f n x.val < a}
  have op (n) : IsOpen (D n) :=
    isOpen_lt (continuousOn_iff_continuous_domRestrict.mp (cf n)) continuous_const
  have cover : univ ⊆ ⋃ n, D n := fun x _ => mem_iUnion.mpr (hit _ x.property)
  have inc : Monotone D :=
    fun _ _ ij x hx => lt_of_le_of_lt (dec _ x.property ij) hx
  obtain ⟨n,sub⟩ := isCompact_univ.elim_directed_cover D op cover inc.directed_le
  exact (eventually_ge_atTop n).mono fun _ ij x hx => inc ij (sub (mem_univ ⟨x,hx⟩))

namespace InverseCapacity
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {Ω K F : Set E} {h : Ω → ℝ}

/-- A negative smooth PSH majorant can preserve any prescribed strict
constant upper bound on a second compact set, even if the two sets
overlap. The neighborhood contains both sets. -/
theorem psh.smooth_negative_below (p : psh Ω h) (ν : Measure E) [ν.IsAddHaarMeasure]
    (op : IsOpen Ω) (bd : ∀ x, h x ∈ Icc (-1:ℝ) 0) (neg : ∀ x, h x < 0)
    (ck : IsCompact K) (ko : K ⊆ Ω) (cf : IsCompact F) (fo : F ⊆ Ω)
    {a : ℝ} (below : ∀ x : Ω, x.val ∈ F → h x < a) :
    ∃ (O : Set E) (u : E → ℝ), IsOpen O ∧ K ∪ F ⊆ O ∧ O ⊆ Ω ∧ ContDiff ℝ ∞ u ∧
      ContinuousPSHOn O u ∧ (∀ x : Ω, x.val ∈ O → h x < u x ∧ u x < 0) ∧
      ∀ x ∈ F, u x < a := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  obtain ⟨L,cl,near,lo⟩ := exists_compact_between (ck.union cf) op (union_subset ko fo)
  have fl : F ⊆ L := subset_union_right.trans (near.trans interior_subset)
  obtain ⟨g,d,reg,lim⟩ := (p.capacityTest_add_one bd).decreasing ν op cl lo
  let f (n : ℕ) (x : E) := g n x + d n
  have cont (n) : Continuous (f n) := (reg n).1.continuous.add continuous_const
  have cut {D : Set E} (cd : IsCompact D) (dl : D ⊆ L) {c : ℝ}
      (hc : ∀ x : Ω, x.val ∈ D → h x < c) :
      ∀ᶠ n in atTop, ∀ x ∈ D, f n x < c + 1 := by
    refine eventually_lt_on_compact_of_antitone cd (fun n => (cont n).continuousOn)
      (fun x hx => (lim x (dl hx)).1.antitone) ?_
    intro x hx
    have conv := (lim x (dl hx)).2
    rw [extension_of_mem (lo (dl hx))] at conv
    exact (conv.eventually (gt_mem_nhds (add_lt_add_left (hc _ hx) 1))).exists
  obtain ⟨n,top,cap⟩ := ((cut cl Subset.rfl (fun x _ => neg x)).and (cut cf fl below)).exists
  refine ⟨interior L,fun x => g n x - (1 - d n),isOpen_interior,near,
    interior_subset.trans lo,(reg n).1.sub contDiff_const,(reg n).2.1.sub_const _,?_,?_⟩
  · intro x hx
    have hx' := interior_subset hx
    obtain ⟨anti,conv⟩ := lim x hx'
    rw [extension_coe] at conv
    have lt := anti.lt_of_tendsto conv n
    have high := top x hx'
    unfold f at high
    constructor <;> linarith only [lt,high]
  · intro x hx
    have high := cap x hx
    unfold f at high
    linarith only [high]

/-- The half-level required for a compact set where the relative
extremal function attains its lower bound. -/
theorem psh.smooth_extremal (p : psh Ω h) (ν : Measure E) [ν.IsAddHaarMeasure]
    (op : IsOpen Ω) (bd : ∀ x, h x ∈ Icc (-1:ℝ) 0) (neg : ∀ x, h x < 0)
    (ck : IsCompact K) (ko : K ⊆ Ω) (cf : IsCompact F) (fo : F ⊆ Ω)
    (eq : ∀ x : Ω, x.val ∈ F → h x = -1) :
    ∃ (O : Set E) (u : E → ℝ), IsOpen O ∧ K ⊆ O ∧ O ⊆ Ω ∧ ContDiff ℝ ∞ u ∧
      ContinuousPSHOn O u ∧ (∀ x : Ω, x.val ∈ O → h x < u x ∧ u x < 0) ∧
      ∀ x ∈ F, u x ≤ -(1/2:ℝ) := by
  have cap (x : Ω) (hx : x.val ∈ F) : h x < -(1/2:ℝ) := by rw [eq x hx]; norm_num
  obtain ⟨O,u,oo,near,sub,sm,psh,strict,lt⟩ :=
    p.smooth_negative_below ν op bd neg ck ko cf fo cap
  exact ⟨O,u,oo,subset_union_left.trans near,sub,sm,psh,strict,fun x hx => (lt x hx).le⟩

end InverseCapacity
end Kahler
