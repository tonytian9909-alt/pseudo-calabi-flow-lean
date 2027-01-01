module

public import Kahler.Pluripotential.EnvelopeSup
public import Mathlib.Topology.Semicontinuity.Basic
import Kahler.Pluripotential.PlurisubharmonicMax

/-! # Canonical truncations in a Kähler class

Zero belongs to the admissible family. Thus the reference envelope
is zero, even if the family is enlarged to upper semicontinuous
competitors. For a bounded potential the truncation and the strict
superlevel set both stabilize, possibly at different indices.
-/
@[expose] public section
namespace Kahler
open Filter Set

/-- The order argument works also for extended-real competitors.
Only admissibility of the zero function matters. -/
theorem zero_obstacle_sup {X T : Type*} [ConditionallyCompleteLattice T] [Zero T]
    {P : (X → T) → Prop} (h : P (fun _ => 0)) (x : X) :
    sSup {r | ∃ v, P v ∧ v ≤ (fun _ => 0) ∧ v x = r} = (0 : T) := by
  refine IsGreatest.csSup_eq ⟨⟨_,h,le_rfl,rfl⟩,?_⟩
  rintro _ ⟨v,_,le,rfl⟩
  exact le x

namespace ComplexCover.Potential
variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} {b : a.Potential} {u v : M → ℝ}

theorem ContinuousPSH.max (hu : b.ContinuousPSH u) (hv : b.ContinuousPSH v) :
    b.ContinuousPSH (fun x => max (u x) (v x)) := by
  intro i
  have eq : b.v i + (fun x => Max.max (u x) (v x)) ∘ a.e i =
      fun z => Max.max ((b.v i + u ∘ a.e i) z) ((b.v i + v ∘ a.e i) z) := by
    funext z
    simp only [Pi.add_apply,Function.comp_apply,max_add_add_left]
  rw [eq]
  exact (hu i).max (hv i)

theorem ContinuousPSH.max_const (hu : b.ContinuousPSH u) (c : ℝ) :
    b.ContinuousPSH (fun x => Max.max (u x) c) :=
  hu.max (b.continuousPSH_const c)

variable (b)

theorem envelope_zero : b.envelope (fun _ => 0) = fun _ => 0 :=
  (b.continuousPSH_const 0).envelope_eq

/-- The same extremal potential is obtained with upper semicontinuous
competitors satisfying the local upper-test condition. -/
theorem envelope_zero_usc (x : M) :
    b.envelope (fun _ => 0) x =
      sSup {r | ∃ v, (UpperSemicontinuous v ∧ a.UpperTest b.metric v) ∧
        v ≤ (fun _ => 0) ∧ v x = r} := by
  rw [b.envelope_zero]
  exact (zero_obstacle_sup (P := fun v => UpperSemicontinuous v ∧ a.UpperTest b.metric v)
    ⟨continuous_const.upperSemicontinuous,(b.continuousPSH_const 0).upperTest⟩ x).symm

noncomputable def truncated (u : M → ℝ) (k : ℕ) : M → ℝ :=
  fun x => max (u x) (b.envelope (fun _ => 0) x - (k:ℝ))

def aboveLevel (u : M → ℝ) (k : ℕ) : Set M :=
  {x | b.envelope (fun _ => 0) x - (k:ℝ) < u x}

theorem truncated_eq (u : M → ℝ) (k : ℕ) : b.truncated u k = fun x => max (u x) (-(k:ℝ)) := by
  unfold truncated
  rw [b.envelope_zero]
  simp only [zero_sub]

theorem aboveLevel_eq (u : M → ℝ) (k : ℕ) : b.aboveLevel u k = {x | -(k:ℝ) < u x} := by
  simp only [aboveLevel, b.envelope_zero, zero_sub]

theorem eventually_truncated_of_bddBelow (low : BddBelow (range u)) :
    ∀ᶠ k in atTop, b.truncated u k = u ∧ b.aboveLevel u k = univ := by
  obtain ⟨c,hc⟩ := low
  obtain ⟨N,hN⟩ := exists_nat_gt (-c)
  filter_upwards [eventually_ge_atTop N] with k hk
  have h (x : M) : -(k:ℝ) < u x :=
    (neg_lt.mp (hN.trans_le (Nat.cast_le.mpr hk))).trans_le (hc (mem_range_self x))
  rw [b.truncated_eq, b.aboveLevel_eq]
  exact ⟨funext fun x => max_eq_left (h x).le, eq_univ_of_forall h⟩

variable {b}

theorem ContinuousPSH.truncated (hu : b.ContinuousPSH u) (k : ℕ) :
    b.ContinuousPSH (b.truncated u k) := by
  rw [b.truncated_eq]
  exact hu.max_const _

theorem ContinuousPSH.isOpen_aboveLevel (hu : b.ContinuousPSH u) (k : ℕ) :
    IsOpen (b.aboveLevel u k) := by
  rw [b.aboveLevel_eq]
  exact isOpen_lt continuous_const hu.continuous

theorem ContinuousPSH.eventually_truncated [CompactSpace M] (hu : b.ContinuousPSH u) :
    ∀ᶠ k in atTop, b.truncated u k = u ∧ b.aboveLevel u k = univ := by
  apply b.eventually_truncated_of_bddBelow
  simpa only [image_univ] using isCompact_univ.bddBelow_image hu.continuous.continuousOn

end ComplexCover.Potential
end Kahler
