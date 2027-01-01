module

public import Kahler.Parabolic.ParabolicPatching
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! # A local range condition for autonomous evolution

All that is required for existence is a neighbourhood of time zero for
one fixed operator. Its length is independent of the forcing, but need
not be uniform in the operator. Uniqueness is a separate energy question.
-/
@[expose] public section
namespace Kahler.Parabolic
open Set Filter
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ι D : E →L[ℝ] F} {T L : ℝ} {a : E} {f : ℝ → F} {u v : ℝ → E}

/-- Solvability for zero initial value on one nondegenerate time interval. -/
def LocalRange (ι D : E →L[ℝ] F) : Prop :=
  ∃ L : ℝ, 0 < L ∧ ∀ f : ℝ → F, ContinuousOn f (Icc 0 L) →
    ∃ u, Solves ι D L 0 f u

/-- Rigidity for the homogeneous problem. -/
def ZeroUnique (ι D : E →L[ℝ] F) : Prop :=
  ∀ ⦃T : ℝ⦄, 0 < T → ∀ ⦃u⦄, Solves ι D T 0 0 u → EqOn u 0 (Icc 0 T)

theorem ZeroUnique.eq (rigid : ZeroUnique ι D) (ht : 0 ≤ T)
    (hu : Solves ι D T a f u) (hv : Solves ι D T a f v) : EqOn u v (Icc 0 T) := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [Icc_self]
    exact eqOn_singleton.mpr (hu.initial.trans hv.initial.symm)
  have diff := hu.sub hv
  rw [sub_self, sub_self] at diff
  exact fun _ hx => sub_eq_zero.mp (rigid ht diff hx)

theorem Solves.add_initial (a : E) (h : Solves ι D L 0 (fun t => f t + D a) u)
    (hf : ContinuousOn f (Icc 0 L)) : Solves ι D L a f (fun t => u t + a) := by
  refine ⟨h.cont.add continuousOn_const, by simp [h.initial], hf, fun t ht => ?_⟩
  simp only [map_add]
  convert (h.deriv t ht).add_const (ι a) using 1
  abel

theorem mapsTo_min_time (ht : 0 ≤ T) : MapsTo (fun t => min t T) (Icc 0 L) (Icc 0 T) :=
  fun _ hx => ⟨le_min hx.1 ht, min_le_right _ _⟩

theorem Solves.restrict_min (h : Solves ι D L a (fun t => f (min t T)) u)
    (ht : 0 ≤ T) (le : T ≤ L) : Solves ι D T a f u :=
  (h.restrict le).congr ht (fun _ _ => rfl) fun _ hx => congrArg f (min_eq_left hx.2)

theorem WellPosed.of_short (hl : 0 < L) (ht : 0 ≤ T)
    (short : ∀ t : ℝ, 0 < t → t ≤ L → WellPosed ι (fun _ => D) 0 t) :
    WellPosed ι (fun _ => D) 0 T := by
  apply WellPosed.of_local ht
  intro x _
  refine ⟨Ioo (x - L/2) (x + L/2), mem_nhdsWithin_of_mem_nhds
    (Ioo_mem_nhds (by linarith) (by linarith)), ?_⟩
  intro r s hrs sub
  have small : s - r ≤ L := by
    linarith only [(sub (left_mem_Icc.mpr hrs.le)).1, (sub (right_mem_Icc.mpr hrs.le)).2]
  apply WellPosed.shift
  exact short _ (sub_pos.mpr hrs) small

theorem LocalRange.wellPosed (exists_zero : LocalRange ι D) (rigid : ZeroUnique ι D)
    (ht : 0 ≤ T) : WellPosed ι (fun _ => D) 0 T := by
  obtain ⟨L,hl,solve⟩ := exists_zero
  refine WellPosed.of_short hl ht ?_
  intro t hpos small a f hf
  have h := hpos.le
  have cf : ContinuousOn (fun x => f (min x t)) (Icc 0 L) :=
    hf.comp (continuous_id.min continuous_const).continuousOn (mapsTo_min_time h)
  obtain ⟨u,hu⟩ := solve _ (cf.add (continuousOn_const (c := D a)))
  have sol := (hu.add_initial a cf).restrict_min h small
  exact ⟨_,sol.initial,⟨sol.cont, sol.deriv⟩, fun _ hv v =>
    rigid.eq h sol ⟨v.cont,hv,hf,v.deriv⟩⟩

theorem WellPosed.autonomous (h : WellPosed ι (fun _ => D) 0 T)
    (a : E) (hf : ContinuousOn f (Icc 0 T)) : ∃ u, Solves ι D T a f u := by
  obtain ⟨u,init,sol,_⟩ := h a f hf
  exact ⟨u,sol.cont,init,hf,sol.deriv⟩

end Kahler.Parabolic
