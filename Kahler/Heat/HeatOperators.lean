module

public import Kahler.Heat.HeatPath
public import Mathlib.Algebra.Order.Module.PositiveLinearMap
public import Mathlib.Topology.ContinuousMap.Ordered
import Kahler.Heat.HeatOrder
import Kahler.Heat.HeatLinearity

/-! # Positive heat operators from classical solvability

Uniqueness is used only at nonnegative times. Extending the operator by
the identity at negative times avoids any PDE assumption there.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open Set
variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X] [CompactSpace X]
  {a : ComplexCover ι κ X} {k : a.Potential} {u v : ℝ → C(X, ℝ)}

theorem HeatPath.le (hu : k.HeatPath u) (hv : k.HeatPath v)
    (h : u 0 ≤ v 0) {t : ℝ} (ht : 0 ≤ t) : u t ≤ v t := by
  have p := (hv.sub hu).nonneg (fun x => sub_nonneg.mpr (ContinuousMap.le_def.mp h x)) ht
  exact ContinuousMap.le_def.mpr fun x => sub_nonneg.mp (p x)

theorem HeatPath.unique (hu : k.HeatPath u) (hv : k.HeatPath v)
    (h : u 0 = v 0) {t : ℝ} (ht : 0 ≤ t) : u t = v t :=
  le_antisymm (hu.le hv h.le ht) (hv.le hu h.ge ht)

theorem HeatSolvable.operators (ex : k.HeatSolvable) :
    ∃ Q : ℝ → C(X, ℝ) →ₚ[ℝ] C(X, ℝ), (∀ t, Q t 1 = 1) ∧ (∀ f, Q 0 f = f) ∧
      ∀ f, k.HeatPath (fun t => Q t f) := by
  classical
  choose u init heat using ex
  let P (t : ℝ) (ht : 0 ≤ t) : C(X, ℝ) →ₚ[ℝ] C(X, ℝ) :=
    { toFun := fun f => u f t
      map_add' := fun f g => (heat _).unique ((heat f).add (heat g)) (by simp [init]) ht
      map_smul' := fun m f => (heat _).unique ((heat f).smul m) (by simp [init]) ht
      monotone' := fun f g h => (heat f).le (heat g) (by rwa [init,init]) ht }
  let Q (t : ℝ) := if ht : 0 ≤ t then P t ht else PositiveLinearMap.id ℝ C(X, ℝ)
  have eq {t : ℝ} (ht : 0 ≤ t) (f : C(X, ℝ)) : Q t f = u f t := by
    rw [show Q t = P t ht from dite_eq_left ht]
    rfl
  refine ⟨Q,fun t => ?_,fun f => (eq le_rfl f).trans (init f),fun f => ?_⟩
  · by_cases ht : 0 ≤ t
    · rw [eq ht]
      exact (heat 1).unique (HeatPath.one k) (init 1) ht
    rw [show Q t = _ from dite_eq_right ht]
    rfl

  · let := a.realAtlas
    refine ⟨⟨(heat f).smooth.congr ?_,?_⟩,(heat f).cont.congr ?_⟩
    · exact fun p hp => congrArg (fun z : C(X, ℝ) => z p.2) (eq (le_of_lt hp.1) f)
    · intro t ht x
      rw [eq ht.le]
      apply ((heat f).generator t ht x).congr_of_eventuallyEq
      filter_upwards [lt_mem_nhds ht] with r hr
      rw [eq (le_of_lt hr)]
    · exact fun p hp => congrArg (fun z : C(X, ℝ) => z p.2) (eq hp.1 f)

end Kahler.ComplexCover.Potential
