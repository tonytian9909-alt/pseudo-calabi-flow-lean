module

public import Kahler.NestedDomains
public import Kahler.Pluripotential.ContactCapacity

/-! # Relative masses and extremals along nested domains

Outer capacities use the same ambient domain. The consecutive capacity
is computed on the open predecessor, a different subtype at each step.
-/
@[expose] public section
noncomputable section
namespace Kahler.InverseCapacity
open Set MeasureTheory

variable {m : ℕ} {D : Set (Fin m → ℂ)} {Ω : ℕ → Set (Fin m → ℂ)}
  {MA : (D → ℝ) → Measure D} {cost : ℕ → ℝ}
local notation "B" => (Fin m → ℂ)

/-- Closed obstacle in the domain where its measure lives. -/
def obstacleSet (D V : Set B) : Set D := Subtype.val ⁻¹' closure V

def obstacleCapacity (D : Set B) (MA : (D → ℝ) → Measure D) (V : Set B) : ℝ :=
  (relativeCapacity (psh D) MA (obstacleSet D V)).toReal

theorem obstacle_interior {V : Set B} (op : IsOpen V) (ne : V.Nonempty)
    (sub : closure V ⊆ D) : (interior (obstacleSet D V)).Nonempty := by
  obtain ⟨x,hx⟩ := ne
  have inc : (Subtype.val ⁻¹' V : Set D) ⊆ obstacleSet D V := preimage_mono subset_closure
  exact ⟨⟨x,sub (subset_closure hx)⟩,interior_maximal inc (op.preimage continuous_subtypeVal) hx⟩

theorem obstacle_order {E : Type*} [TopologicalSpace E] {P : (E → ℝ) → Prop}
    {U V : Set E} {h k : E → ℝ} (const : P (fun _ => -1)) (sub : V ⊆ U)
    (u : UpperRegularization (relativeSup P U) h) (v : UpperRegularization (relativeSup P V) k) :
    h ≤ k := by
  apply u.least _ v.usc
  refine le_trans ?_ v.major
  intro x
  have ne : {a | ∃ f, P f ∧ (∀ y, f y ≤ 0) ∧ (∀ y ∈ U, f y ≤ -1) ∧ f x = a}.Nonempty :=
    ⟨-1,fun _ => -1,const,fun _ => neg_nonpos.mpr zero_le_one,fun _ _ => le_rfl,rfl⟩
  refine csSup_le ne ?_
  rintro _ ⟨f,p,neg,obs,rfl⟩
  exact le_relativeSup p neg (fun y hy => obs y (sub hy)) x

namespace NestedDomains

theorem consecutive (n : NestedDomains Ω cost) (bt : LocalBedfordTaylor m) (j : ℕ) :
    ∃ M, LocalOperator (Ω j) M ∧
      relativeCapacity (psh (Ω j)) M (obstacleSet (Ω j) (Ω (j+1))) ≠ ⊤ ∧
      0 < obstacleCapacity (Ω j) M (Ω (j+1)) ∧
      obstacleCapacity (Ω j) M (Ω (j+1)) ≤ cost j := by
  have dom := n.hyper j
  have next := n.hyper (j+1)
  obtain ⟨M,ma⟩ := bt.measures dom.isOpen
  have pos := ma.capacity_pos dom.isOpen dom.bounded
    (obstacle_interior next.isOpen next.isConnected.nonempty (n.inside j))
  have upper := n.bound j M ma
  have fin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top upper
  have hc := ENNReal.ofReal_pos.mp (pos.trans_le upper)
  exact ⟨M,ma,fin,ENNReal.toReal_pos pos.ne' fin,
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top upper).trans_eq (ENNReal.toReal_ofReal hc.le)⟩

/-- The nested ambient extremals are automatically ordered. All
orders and the energy data refer to the same representatives. -/
theorem ambient (n : NestedDomains Ω cost) (ref : RelativeReferences m) (hm : 0 < m)
    (dom : Hyperconvex D) (sub : closure (Ω 0) ⊆ D) (ma : LocalOperator D MA)
    (gap : NegligibleGap D MA) :
    ∃ h : ℕ → D → ℝ, Monotone h ∧ ∀ j,
      UpperRegularization (relativeSup (boundedPSH D) (obstacleSet D (Ω j))) (h j) ∧
      psh D (h j) ∧ ZeroLowerBoundary (h j) ∧ (∀ x, h j x ∈ Icc (-1:ℝ) 0) ∧
      relativeCapacity (psh D) MA (obstacleSet D (Ω j)) ≠ ⊤ ∧
      Extremal MA m (h j) (obstacleCapacity D MA (Ω j)) := by
  have inc (j) := (n.closure_subset j).trans sub
  have comp (j) : IsCompact (obstacleSet D (Ω j)) :=
    Topology.IsInducing.subtypeVal.isCompact_preimage' (n.compact j)
      (by rw [Subtype.range_coe]; exact inc j)
  have ex (j) := ref.extremal hm dom ma gap (comp j)
    (obstacle_interior (n.hyper j).isOpen (n.hyper j).isConnected.nonempty (inc j))
  refine ⟨fun j => (ex j).choose,?_,fun j => (ex j).choose_spec⟩
  intro i j le
  exact obstacle_order (boundedPSH_const D (-1)) (preimage_mono (closure_mono (n.antitone le)))
    (ex i).choose_spec.1 (ex j).choose_spec.1

end NestedDomains
end Kahler.InverseCapacity
