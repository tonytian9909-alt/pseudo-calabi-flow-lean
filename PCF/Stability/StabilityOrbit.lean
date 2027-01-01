module

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Topology.Order.Compact
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-! # Local stability modulo automorphisms, Chen–Zheng §§7.1–7.2

Use a fixed time step instead of first exit times. A compact set of smoothed
representatives and rigidity at zero energy suffice to return to the small
initial-data ball. There is no choice of a continuous nearest-point map.
-/
@[expose] public section
namespace PCF.ParabolicTheory.Stability
open Set

variable {H G : Type*} [Group G] [MulAction G H] {size E : H → ℝ}
  {K : Set H} {r R τ : ℝ}

/-- Lemma 7.6. The two-point Mabuchi functional is invariant when
both endpoints are transformed. The energy of the transformed reference
is zero since it too minimizes the normalized functional. -/
theorem invariant_of_cocycle (M : H → H → ℝ) (base : H)
    (normalize : ∀ h, M base h = E h)
    (cocycle : ∀ x y z, M x z = M x y + M y z)
    (pull : ∀ g : G, ∀ x y : H, M (g • x) (g • y) = M x y)
    (orbit : ∀ g : G, E (g • base) = 0) (g : G) (x : H) : E (g • x) = E x := by
  rw [← normalize, cocycle base (g • base), pull, normalize, orbit, zero_add, normalize]

/-- Compact separation in the complement of an open set. The inequality
at the selected threshold need not be strict. -/
theorem low_energy [TopologicalSpace H] (compact : IsCompact K)
    (cont : ContinuousOn E K) {U : Set H} (op : IsOpen U)
    (rigid : ∀ x ∈ K, E x ≤ 0 → x ∈ U) :
    ∃ d : ℝ, 0 < d ∧ ∀ x ∈ K, E x ≤ d → x ∈ U := by
  by_cases ne : (K ∩ Uᶜ).Nonempty
  · obtain ⟨x, hx, hmin⟩ := (compact.inter_right op.isClosed_compl).exists_isMinOn ne
      (cont.mono inter_subset_left)
    have hp : 0 < E x := lt_of_not_ge fun h => hx.2 (rigid x hx.1 h)
    refine ⟨E x / 2, half_pos hp, fun y hy hd => ?_⟩
    exact by_contra fun h => (half_lt_self hp).not_ge ((hmin ⟨hy, h⟩).trans hd)
  · exact ⟨1, one_pos, fun y hy _ => by_contra fun h => ne ⟨y, hy, h⟩⟩

/-- The sublevel lemma (7.7) only needs some automorphism at each
restart. For the trivial group the original representative is retained. -/
theorem recenter [TopologicalSpace H] (compact : IsCompact K)
    (cont : ContinuousOn E K)
    (action : ∀ g : G, Continuous (fun x => size (g • x)))
    (rigid : ∀ x ∈ K, E x ≤ 0 → ∃ g : G, size (g • x) = 0) (hr : 0 < r) :
    ∃ d : ℝ, 0 < d ∧ ∀ x ∈ K, E x ≤ d → ∃ g : G, size (g • x) < r := by
  let U := ⋃ g : G, {x | size (g • x) < r}
  have op : IsOpen U := isOpen_iUnion fun g => isOpen_lt (action g) continuous_const
  obtain ⟨d, hd, sep⟩ := low_energy compact cont op fun x hx he => by
    obtain ⟨g, hg⟩ := rigid x hx he
    exact mem_iUnion.mpr ⟨g, hg.trans_lt hr⟩
  exact ⟨d, hd, fun x hx he => mem_iUnion.mp (sep x hx he)⟩

/-- The one-window conclusion needed from local theory and uniqueness.
This is a property of a path on its maximal interval. -/
def Restart (G : Type*) [Group G] [MulAction G H] (size E : H → ℝ)
    (K : Set H) (r R τ : ℝ) (φ : ℝ → H) (I : Set ℝ) : Prop :=
  ∀ s ∈ I, ∀ g : G, size (g • φ s) < r →
    Ico s (s + 2*τ) ⊆ I ∧
    E (φ (s+τ)) ≤ E (φ s) ∧
    (∀ t ∈ Ico s (s + 2*τ), size (g • φ t) < R) ∧
    (∀ t ∈ Ico (s+τ) (s + 2*τ), g • φ t ∈ K)

/-- No accumulation of changes of gauge. The overlap supplies compactness
on the entire late interval, including switching times. -/
theorem iterate {I : Set ℝ} {φ : ℝ → H} {d : ℝ}
    (hp : 0 < τ) (inv : ∀ g : G, ∀ x, E (g • x) = E x)
    (sep : ∀ x ∈ K, E x ≤ d → ∃ g : G, size (g • x) < r)
    (start : 0 ∈ I) (small : size (φ 0) < r) (low : E (φ 0) ≤ d)
    (step : Restart G size E K r R τ φ I) :
    Ici 0 ⊆ I ∧ ∀ t : ℝ, 0 ≤ t → ∃ g : G, size (g • φ t) < R ∧
      (τ ≤ t → g • φ t ∈ K) := by
  have grid (j : ℕ) : (j : ℝ)*τ ∈ I ∧ E (φ (j*τ)) ≤ d ∧
      ∃ g : G, size (g • φ (j*τ)) < r := by
    induction j with
    | zero =>
      simp only [Nat.cast_zero, zero_mul]
      exact ⟨start, low, 1, by simpa only [one_smul] using small⟩
    | succ j ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      obtain ⟨hi, he, g, hg⟩ := ih
      obtain ⟨sub, le, _, regular⟩ := step _ hi g hg
      have ht : (j:ℝ)*τ + τ < j*τ + 2*τ := by linarith
      have hd := le.trans he
      have hE : E (g • φ (j*τ+τ)) ≤ d := by rw [inv]; exact hd
      obtain ⟨u, hu⟩ := sep _ (regular _ ⟨le_rfl, ht⟩) hE
      exact ⟨sub ⟨le_add_of_nonneg_right hp.le, ht⟩, hd, u*g, by rwa [mul_smul]⟩
  have cover (t : ℝ) (ht : 0 ≤ t) :
      ∃ j : ℕ, t ∈ Ico (j*τ) (j*τ+2*τ) ∧ (τ ≤ t → j*τ+τ ≤ t) := by
    by_cases h : τ ≤ t
    · let u := (t-τ)/τ
      have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr h) hp.le
      have lo := (le_div_iff₀ hp).mp (Nat.floor_le hu)
      have hi := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one u)
      refine ⟨⌊u⌋₊, ⟨?_, ?_⟩, fun _ => ?_⟩ <;> linarith
    · refine ⟨0, ⟨by simpa only [Nat.cast_zero, zero_mul] using ht, ?_⟩, fun a => (h a).elim⟩
      simp only [Nat.cast_zero, zero_mul, zero_add]
      linarith
  have all (t : ℝ) (ht : 0 ≤ t) :
      t ∈ I ∧ ∃ g : G, size (g • φ t) < R ∧ (τ ≤ t → g • φ t ∈ K) := by
    obtain ⟨j, hw, hl⟩ := cover t ht
    obtain ⟨hi, _, g, hg⟩ := grid j
    obtain ⟨sub, _, bound, regular⟩ := step _ hi g hg
    exact ⟨sub hw, g, bound t hw, fun h => regular t ⟨hl h, hw.2⟩⟩
  exact ⟨fun t ht => (all t ht).1, fun t ht => (all t ht).2⟩

end PCF.ParabolicTheory.Stability
