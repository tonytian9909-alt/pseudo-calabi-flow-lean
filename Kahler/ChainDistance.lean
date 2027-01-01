module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Basic.Real.Pointwise

/-! # Distances obtained by joining weighted edges

An edge may have several admissible lengths. Reversal is built into
chains, so the input relation need not be symmetric. Linkedness ensures
that the infimum defining the distance is over a nonempty set.
-/
@[expose] public section
noncomputable section
namespace Kahler
open Set
open scoped Pointwise

variable {X : Type*}

/-- A finite undirected chain of prescribed total length. -/
inductive Chain (w : X → X → ℝ → Prop) : X → X → ℝ → Prop
  | refl (x : X) : Chain w x x 0
  | edge {x y : X} {r : ℝ} (hr : 0 ≤ r) (e : w x y r) : Chain w x y r
  | reverse {x y : X} {r : ℝ} (p : Chain w x y r) : Chain w y x r
  | append {x y z : X} {r s : ℝ} (p : Chain w x y r) (q : Chain w y z s) :
      Chain w x z (r + s)

namespace Chain

def distance (w : X → X → ℝ → Prop) (x y : X) := sInf {r | Chain w x y r}

def Linked (w : X → X → ℝ → Prop) : Prop := ∀ x y, ∃ r, Chain w x y r

variable {w v : X → X → ℝ → Prop} {x y : X} {r L : ℝ}

theorem nonneg (p : Chain w x y r) : 0 ≤ r := by
  induction p with
  | refl => exact le_rfl
  | edge hr _ => exact hr
  | reverse _ ih => exact ih
  | append _ _ ih jh => exact add_nonneg ih jh

private theorem bounded (w : X → X → ℝ → Prop) (x y : X) :
    BddBelow {r | Chain w x y r} := ⟨0, fun _ h => nonneg h⟩

theorem distance_le (p : Chain w x y r) : distance w x y ≤ r :=
  csInf_le (bounded w x y) p

theorem distance_nonneg (w : X → X → ℝ → Prop) (x y : X) : 0 ≤ distance w x y :=
  Real.sInf_nonneg fun _ h => nonneg h

@[simp] theorem diag (w : X → X → ℝ → Prop) (x : X) : distance w x x = 0 :=
  le_antisymm (refl x).distance_le (distance_nonneg w x x)

theorem symm (w : X → X → ℝ → Prop) (x y : X) : distance w x y = distance w y x :=
  congrArg sInf (Set.ext fun _ => ⟨fun p => reverse p, fun p => reverse p⟩)

theorem Linked.of_isGLB {d : X → X → ℝ} (h : ∀ x y, IsGLB {r | Chain w x y r} (d x y)) :
    Linked w := fun x y => (h x y).nonempty

theorem Linked.isGLB (hw : Linked w) (x y : X) :
    IsGLB {r | Chain w x y r} (distance w x y) :=
  isGLB_csInf (hw x y) (bounded w x y)

theorem distance_eq (h : IsGLB {r | Chain w x y r} L) : distance w x y = L :=
  h.sInf_eq

theorem triangle (hw : Linked w) (x y z : X) :
    distance w x z ≤ distance w x y + distance w y z := by
  refine sub_le_iff_le_add.mp (le_csInf (hw x y) fun r p => sub_le_iff_le_add.mpr ?_)
  refine sub_le_iff_le_add'.mp (le_csInf (hw y z) fun s q => sub_le_iff_le_add'.mpr ?_)
  exact (append p q).distance_le

/-- A comparison on single edges extends to the same comparison of
total lengths, including when the multiplier vanishes. -/
theorem scale (p : Chain w x y r) (h : 0 ≤ L)
    (map : ∀ x y r, 0 ≤ r → w x y r → v x y (L * r)) : Chain v x y (L * r) := by
  induction p with
  | refl x => rw [mul_zero]; exact refl x
  | edge hr e => exact edge (mul_nonneg h hr) (map _ _ _ hr e)
  | reverse _ ih => exact ih.reverse
  | append _ _ ih jh => rw [mul_add]; exact ih.append jh

/-- No minimizing chain is required. -/
theorem compare (hw : Linked w) (h : 0 ≤ L)
    (map : ∀ x y r, 0 ≤ r → w x y r → v x y (L * r)) :
    Linked v ∧ ∀ x y, distance v x y ≤ L * distance w x y := by
  constructor
  · intro x y
    obtain ⟨r, p⟩ := hw x y
    exact ⟨L * r, p.scale h map⟩
  intro x y
  change distance v x y ≤ L • sInf {r | Chain w x y r}
  rw [← Real.sInf_smul_of_nonneg h]
  refine csInf_le_csInf (bounded v x y) (Set.Nonempty.smul_set (hw x y)) ?_
  intro r hr
  obtain ⟨s, p, rfl⟩ := mem_smul_set.mp hr
  exact scale p h map

end Chain
end Kahler
