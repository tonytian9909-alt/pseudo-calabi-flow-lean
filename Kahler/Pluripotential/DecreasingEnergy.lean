module

public import Kahler.Energy.CoverAubinCocycle
public import Kahler.Pluripotential.DecreasingProduct
import Kahler.CoverPartition
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith

/-! # Independence of energy under bounded decreasing approximation

The pointwise limit need not be continuous. Compactness compares one
decreasing sequence with one fixed member of another, up to an arbitrary
positive constant. The cocycle and the endpoint integral bound then
compare their energies. There is no uniform ellipticity assumption.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MeasureTheory Filter Set
open scoped Topology

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover ι κ X} {b : a.Potential} {f : X → ℝ}

section Order
variable {u v : a.Potential} {φ ψ : X → ℝ} (h : b.Represents u φ)
  (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

include h

theorem Represents.aubinMabuchi_lower {L : ℝ} (lo : ∀ x, L ≤ φ x) :
    L ≤ b.aubinMabuchi ν u φ := by
  have int := (a.continuous_test h.twice).integrable_of_hasCompactSupport
    (μ := u.probability ν) (HasCompactSupport.of_compactSpace _)
  refine le_trans ?_ (h.energy_bounds a.cutoffs ν).1
  simpa only [integral_const, probReal_univ, one_smul] using
    integral_mono (integrable_const L) int lo

/-- Monotonicity and constant shifts in a single inequality. -/
theorem Represents.aubinMabuchi_le_add (k : b.Represents v ψ)
    {c : ℝ} (le : ∀ x, φ x ≤ ψ x + c) :
    b.aubinMabuchi ν u φ ≤ b.aubinMabuchi ν v ψ + c := by
  have low := (h.diff k).aubinMabuchi_lower ν (L := -c) (fun x => by
    rw [Pi.sub_apply]
    linarith only [le x])
  rw [← h.aubinMabuchi_cocycle a.cutoffs ν k] at low
  linarith only [low]

theorem Represents.aubinMabuchi_mono (k : b.Represents v ψ) (le : φ ≤ ψ) :
    b.aubinMabuchi ν u φ ≤ b.aubinMabuchi ν v ψ := by
  simpa only [add_zero] using h.aubinMabuchi_le_add ν k (c := 0)
    (fun x => by simpa only [add_zero] using le x)

end Order

/-- A continuous majorant of the limit dominates the entire tail
after an arbitrarily small upward shift. No continuity of f is needed. -/
theorem eventually_below_majorant {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    {p : ℕ → Y → ℝ} {l q : Y → ℝ} (cont : ∀ j, Continuous (p j))
    (anti : Antitone p) (lim : ∀ x, Tendsto (fun j => p j x) atTop (𝓝 (l x)))
    (cq : Continuous q) (le : l ≤ q) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ j in atTop, ∀ x, p j x ≤ q x + ε := by
  let U (j : ℕ) := {x | p j x < q x + ε}
  have op (j) : IsOpen (U j) := isOpen_lt (cont j) (cq.add continuous_const)
  have cover : univ ⊆ ⋃ j, U j := by
    intro x _
    exact mem_iUnion.mpr ((lim x).eventually
      (gt_mem_nhds ((le x).trans_lt (lt_add_of_pos_right _ pos)))).exists
  have inc : Monotone U := fun _ _ jk x hx => lt_of_le_of_lt (anti jk x) hx
  obtain ⟨j,sub⟩ := isCompact_univ.elim_directed_cover U op cover inc.directed_le
  exact (eventually_ge_atTop j).mono fun k hk x =>
    (anti hk x).trans (show p j x < q x + ε from sub (mem_univ x)).le

variable {v w : ℕ → a.Potential} {φ ψ : ℕ → X → ℝ}
  (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

private theorem limit_le_term {Y : Type*} {p : ℕ → Y → ℝ} {l : Y → ℝ}
    (anti : Antitone p) (lim : ∀ x, Tendsto (fun j => p j x) atTop (𝓝 (l x)))
    (j : ℕ) : l ≤ p j :=
  fun x => le_of_tendsto (lim x) ((eventually_ge_atTop j).mono fun _ hj => anti hj x)

/-- The infimum is finite because the common scalar lower bound
persists under integration against each probability measure. -/
theorem tendsto_decreasing_energy
    (rep : ∀ j, b.Represents (v j) (φ j)) (anti : Antitone φ)
    (lim : ∀ x, Tendsto (fun j => φ j x) atTop (𝓝 (f x)))
    (lower : ∃ L : ℝ, ∀ x, L ≤ f x) :
    Tendsto (fun j => b.aubinMabuchi ν (v j) (φ j)) atTop
      (𝓝 (⨅ j, b.aubinMabuchi ν (v j) (φ j))) := by
  obtain ⟨L,lo⟩ := lower
  refine tendsto_atTop_ciInf (fun j k jk =>
    (rep k).aubinMabuchi_mono ν (rep j) (anti jk)) ⟨L,forall_mem_range.mpr fun j => ?_⟩
  exact (rep j).aubinMabuchi_lower ν fun x => (lo x).trans (limit_le_term anti lim j x)

private theorem energy_limit_le
    (pv : ∀ j, b.Represents (v j) (φ j)) (av : Antitone φ)
    (lv : ∀ x, Tendsto (fun j => φ j x) atTop (𝓝 (f x)))
    (pw : ∀ j, b.Represents (w j) (ψ j)) (aw : Antitone ψ)
    (lw : ∀ x, Tendsto (fun j => ψ j x) atTop (𝓝 (f x)))
    {E F : ℝ}
    (ev : Tendsto (fun j => b.aubinMabuchi ν (v j) (φ j)) atTop (𝓝 E))
    (ew : Tendsto (fun j => b.aubinMabuchi ν (w j) (ψ j)) atTop (𝓝 F)) : E ≤ F := by
  refine ge_of_tendsto ew (Eventually.of_forall fun k => le_of_forall_pos_le_add fun ε pos => ?_)
  have tail := eventually_below_majorant (fun j => a.continuous_test (pv j).twice) av lv
    (a.continuous_test (pw k).twice) (limit_le_term aw lw k) pos
  exact le_of_tendsto ev (tail.mono fun j hj => (pv j).aubinMabuchi_le_add ν (pw k) hj)

/-- Independence of the chosen approximation. Only `Represents` is
required for each term, including for interpolated sequences. -/
theorem common_energy_of_decreasing
    (pv : ∀ j, b.Represents (v j) (φ j)) (av : Antitone φ)
    (lv : ∀ x, Tendsto (fun j => φ j x) atTop (𝓝 (f x)))
    (pw : ∀ j, b.Represents (w j) (ψ j)) (aw : Antitone ψ)
    (lw : ∀ x, Tendsto (fun j => ψ j x) atTop (𝓝 (f x)))
    (lower : ∃ L : ℝ, ∀ x, L ≤ f x) :
    ∃ E : ℝ, Tendsto (fun j => b.aubinMabuchi ν (v j) (φ j)) atTop (𝓝 E) ∧
      Tendsto (fun j => b.aubinMabuchi ν (w j) (ψ j)) atTop (𝓝 E) := by
  have ev := tendsto_decreasing_energy ν pv av lv lower
  have ew := tendsto_decreasing_energy ν pw aw lw lower
  have eq := le_antisymm (energy_limit_le ν pv av lv pw aw lw ev ew)
    (energy_limit_le ν pw aw lw pv av lv ew ev)
  exact ⟨_,ev,by rw [eq]; exact ew⟩

theorem DecreasesTo.common_energy (h : b.DecreasesTo f v φ) (ν : Measure (ι → ℂ))
    [ν.IsAddHaarMeasure] (k : b.DecreasesTo f w ψ) (lower : ∃ L : ℝ, ∀ x, L ≤ f x) :
    ∃ E : ℝ, Tendsto (fun j => b.aubinMabuchi ν (v j) (φ j)) atTop (𝓝 E) ∧
      Tendsto (fun j => b.aubinMabuchi ν (w j) (ψ j)) atTop (𝓝 E) :=
  common_energy_of_decreasing ν h.represents h.antitone h.pointwise
    k.represents k.antitone k.pointwise lower

/-- Fix the same endpoint and parameter on both segments. The two
families of metrics are passed by their representative identities. -/
theorem DecreasesTo.common_segment_energy (h : b.DecreasesTo f v φ) (ν : Measure (ι → ℂ))
    [ν.IsAddHaarMeasure] (k : b.DecreasesTo f w ψ) (lower : ∃ L : ℝ, ∀ x, L ≤ f x)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) {χ : X → ℝ} (cχ : Continuous χ)
    {v' w' : ℕ → a.Potential}
    (pv : ∀ j, b.Represents (v' j) ((1-t) • φ j + t • χ))
    (pw : ∀ j, b.Represents (w' j) ((1-t) • ψ j + t • χ)) :
    ∃ E : ℝ, Tendsto (fun j => b.aubinMabuchi ν (v' j) ((1-t) • φ j + t • χ)) atTop (𝓝 E) ∧
      Tendsto (fun j => b.aubinMabuchi ν (w' j) ((1-t) • ψ j + t • χ)) atTop (𝓝 E) := by
  obtain ⟨L,lo⟩ := lower
  obtain ⟨C,cap⟩ := (isCompact_range cχ).bddBelow
  have nn := sub_nonneg.mpr ht.2
  have anti {p : ℕ → X → ℝ} (hp : Antitone p) :
      Antitone (fun j => (1-t) • p j + t • χ) :=
    fun _ _ jk x => add_le_add (mul_le_mul_of_nonneg_left (hp jk x) nn) le_rfl
  refine common_energy_of_decreasing ν (f := (1-t) • f + t • χ)
    pv (anti h.antitone) (fun x => ?_) pw (anti k.antitone) (fun x => ?_)
    ⟨(1-t)*L + t*C,fun x => ?_⟩
  · exact ((h.pointwise x).const_mul (1-t)).add_const (t * χ x)
  · exact ((k.pointwise x).const_mul (1-t)).add_const (t * χ x)
  · exact add_le_add (mul_le_mul_of_nonneg_left (lo x) nn)
      (mul_le_mul_of_nonneg_left (cap (mem_range_self x)) ht.1)

end Kahler.ComplexCover.Potential
