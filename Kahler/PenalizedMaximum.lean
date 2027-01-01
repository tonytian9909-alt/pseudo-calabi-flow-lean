module

public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Algebra.Field
public import Mathlib.Topology.Instances.Real.Lemmas

/-! # Moving a constrained maximum into an open set

Only the part of the boundary where the objective is nonnegative
requires a quantitative penalty. The constraint set need not be smooth.
-/
@[expose] public section
namespace Kahler
open Set

variable {X : Type*} [TopologicalSpace X] [T2Space X]
  {K V : Set X} {f p : X → ℝ}

/-- A positive value on the zero set of `p` and strict negativity on the
excluded part of that zero set ensure an interior penalized maximizer. -/
theorem exists_penalized_max (hk : IsCompact K) (op : IsOpen V)
    (cf : ContinuousOn f K) (cp : ContinuousOn p K) (nn : ∀ x ∈ K, 0 ≤ p x)
    {a : X} (ha : a ∈ K) (good : 0 < f a) (zero : p a = 0)
    (bad : ∀ x ∈ K, x ∉ V → p x = 0 → f x < 0) :
    ∃ L : ℝ, 0 < L ∧ ∃ x ∈ K, x ∈ V ∧ IsMaxOn (fun y => f y - L * p y) K x := by
  let B := {x | x ∈ K ∧ 0 ≤ f x} ∩ Vᶜ
  have sub : B ⊆ K := fun _ hx => hx.1.1
  have comp : IsCompact B := hk.of_isClosed_subset
    ((hk.isClosed.isClosed_le continuousOn_const cf).inter op.isClosed_compl) sub
  have pos (x) (hx : x ∈ B) : 0 < p x :=
    (nn x (sub hx)).lt_of_ne (fun eq => (bad x (sub hx) hx.2 eq.symm).not_ge hx.1.2)
  obtain ⟨D,cap⟩ := comp.bddAbove_image
    ((cf.mono sub).div (cp.mono sub) (fun x hx => (pos x hx).ne'))
  let L := max 1 D
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨x,hx,high⟩ := hk.exists_isMaxOn ⟨a,ha⟩
    (cf.sub (continuousOn_const.mul cp : ContinuousOn (fun y => L * p y) K))
  refine ⟨L,hL,x,hx,?_,high⟩
  by_contra out
  have h : 0 < f x - L * p x := by
    have m : f a - L * p a ≤ f x - L * p x := high ha
    rw [zero,mul_zero,sub_zero] at m
    exact good.trans_le m
  have bx : x ∈ B := ⟨⟨hx,(mul_nonneg hL.le (nn x hx)).trans (sub_pos.mp h).le⟩,out⟩
  have est : f x / p x ≤ D := cap (mem_image_of_mem _ bx)
  exact (sub_pos.mp h).not_ge ((div_le_iff₀ (pos x bx)).mp (est.trans (le_max_right _ _)))

end Kahler
