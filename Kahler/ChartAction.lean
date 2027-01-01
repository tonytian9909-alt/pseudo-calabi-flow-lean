module

public import Mathlib.Topology.OpenPartialHomeomorph.Continuity
public import Mathlib.Topology.Separation.Hausdorff

/-! # Transporting a compactly supported family of homeomorphisms

A common compact support in the chart gives an open set on which every
map and inverse extends by the identity. The parameter space is arbitrary.
-/
@[expose] public section
namespace Kahler
open Set Filter
open scoped Topology

variable {W X A : Type*} [TopologicalSpace W] [TopologicalSpace X] [TopologicalSpace A]

theorem chart_action [T2Space X] (e : OpenPartialHomeomorph W X) {K : Set W}
    (hk : IsCompact K) (sub : K ⊆ e.source) (f : A → W ≃ₜ W)
    (fix : ∀ a y, y ∉ K → f a y = y)
    (cf : Continuous (fun z : A × W => f z.1 z.2))
    (ci : Continuous (fun z : A × W => (f z.1).symm z.2)) :
    ∃ g : A → X ≃ₜ X, Continuous (fun z : A × X => g z.1 z.2) ∧
      Continuous (fun z : A × X => (g z.1).symm z.2) ∧
      (∀ a y, y ∈ e.source → g a (e y) = e (f a y)) ∧
      (∀ a x, x ∉ e '' K → g a x = x) := by
  classical
  let lift (h : W ≃ₜ W) (x : X) := if x ∈ e.target then e (h (e.symm x)) else x
  have chart (h : W ≃ₜ W) (y : W) (hy : y ∈ e.source) : lift h (e y) = e (h y) := by
    simp only [lift, ite_eq_left (e.map_source hy), e.left_inv hy]
  have outside (h : W ≃ₜ W) (id : ∀ y, y ∉ K → h y = y)
      (x : X) (hx : x ∉ e '' K) : lift h x = x := by
    by_cases t : x ∈ e.target
    · have out : e.symm x ∉ K := fun hy => hx ⟨_, hy, e.right_inv t⟩
      simp only [lift, ite_eq_left t, id _ out, e.right_inv t]
    · exact ite_eq_right t
  have maps (h : W ≃ₜ W) (id : ∀ y, y ∉ K → h y = y) : MapsTo h e.source e.source := by
    intro y hy
    by_contra out
    have he := h.injective (id (h y) (fun mem => out (sub mem)))
    exact out (he.symm ▸ hy)
  have inv (h : W ≃ₜ W) (id : ∀ y, y ∉ K → h y = y) :
      Function.LeftInverse (lift h.symm) (lift h) := by
    intro x
    by_cases t : x ∈ e.target
    · rw [show lift h x = e (h (e.symm x)) from ite_eq_left t,
        chart _ _ (maps h id (e.map_target t)), h.symm_apply_apply, e.right_inv t]
    · simp only [lift, ite_eq_right t]
  have joint (p : A → W ≃ₜ W) (id : ∀ a y, y ∉ K → p a y = y)
      (cp : Continuous (fun z : A × W => p z.1 z.2)) :
      Continuous (fun z : A × X => lift (p z.1) z.2) := by
    refine continuous_iff_continuousAt.mpr fun z => ?_
    by_cases t : z.2 ∈ e.target
    · have first : ContinuousAt (fun q : A × X => (q.1, e.symm q.2)) z :=
        continuousAt_fst.prodMk ((e.continuousAt_symm t).comp continuousAt_snd)
      have mid : ContinuousAt (fun q : A × X => p q.1 (e.symm q.2)) z :=
        cp.continuousAt.comp first
      refine ((e.continuousAt (maps _ (id z.1) (e.map_target t))).comp_of_eq mid rfl).congr ?_
      filter_upwards [continuousAt_snd.eventually (e.open_target.eventually_mem t)] with q hq
      exact (ite_eq_left hq).symm
    · have cl := (hk.image_of_continuousOn (e.continuousOn.mono sub)).isClosed
      have out : z.2 ∉ e '' K := fun ⟨_, hy, eq⟩ => t (eq ▸ e.map_source (sub hy))
      refine continuousAt_snd.congr ?_
      filter_upwards [continuousAt_snd.eventually (cl.isOpen_compl.eventually_mem out)] with q hq
      exact (outside _ (id q.1) _ hq).symm
  have back (a : A) (y : W) (hy : y ∉ K) : (f a).symm y = y :=
    (f a).symm_apply_eq.mpr (fix a y hy).symm
  have forward := joint f fix cf
  have backward := joint (fun a => (f a).symm) back ci
  let g (a : A) : X ≃ₜ X := {
    toFun := lift (f a)
    invFun := lift (f a).symm
    left_inv := inv _ (fix a)
    right_inv := inv _ (back a)
    continuous_toFun := forward.comp (continuous_const.prodMk continuous_id)
    continuous_invFun := backward.comp (continuous_const.prodMk continuous_id) }
  exact ⟨g, forward, backward, fun a => chart (f a), fun a => outside _ (fix a)⟩

end Kahler
