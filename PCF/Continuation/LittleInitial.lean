module

public import PCF.Flow.Unified
public import PCF.ShortTime.GlobalRestart
import Mathlib.Tactic.Linarith

/-! # Global solutions from admissible little Hölder data

The time-zero value is an actual strong coordinate. Smooth states are
read only at strictly positive times, even in the uniqueness statement.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow.CoverModel
open Kahler MeasureTheory Set PCF.Flow.ParabolicTheory
open scoped ContDiff

variable {H X κ E F Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] [Nonempty X] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ν : Measure (Fin n → ℂ)} [haar : ν.IsAddHaarMeasure]
  {P : PCF.ParabolicTheory.Poisson E Y} {ι : E →L[ℝ] F} {log : E → F}
  {c : CoverModel H a ν (P.evolution ι log)}
variable [CompleteSpace E] [CompleteSpace F] [CompleteSpace Y]

variable {u : ℝ → E}

/-- Keep the initial trace in the Banach space. The geometric problem
can be restarted at every positive time with no further additive shift. -/
structure NormalizedPath (c : CoverModel H a ν (P.evolution ι log)) (u : ℝ → E) : Prop where
  strong : (P.evolution ι log).Solution u (Ici 0)
  zero : ∀ t ∈ Ici 0, c.energy (u t) = 0
  represented : ∀ t ∈ Ioi 0, c.coord (c.state (u t)) = u t
  restart : ∀ s : ℝ, 0 < s → c.model.Solution (fun t => c.state (u (t+s))) (Ici 0)

variable (r : c.Analysis) (e : c.Estimates)
include r

namespace Analysis

theorem interior_state {T : ℝ} (sol : (P.evolution ι log).Solution u (Ico 0 T))
    (z : c.energy (u 0) = 0) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    c.coord (c.state (u t)) = u t :=
  r.geometry.recover (sol.adm (Ioo_subset_Ico_self ht)) (r.geometry.regularize r.theory sol ht)
    (r.data.realization.invariant sol z t (Ioo_subset_Ico_self ht))

theorem normalized_path (sol : (P.evolution ι log).Solution u (Ici 0))
    (z : c.energy (u 0) = 0) : c.NormalizedPath u := by
  have sub (t : ℝ) : Ico 0 (t+1) ⊆ Ici 0 := fun _ ht => ht.1
  have rep (t : ℝ) (ht : 0 < t) : c.coord (c.state (u t)) = u t :=
    r.interior_state (sol.restrict (sub t)) z ⟨ht,lt_add_one t⟩
  refine ⟨sol, fun t ht => r.data.realization.invariant (sol.restrict (sub t)) z t
    ⟨ht,lt_add_one t⟩,rep,?_⟩
  intro s hs
  apply Model.Solution.locality c.smooth_local
  intro t _
  have tr := sol.translate (s := s) (J := Ico 0 (t+1))
    (fun j ht => show 0 ≤ s + j from add_nonneg hs.le ht.1)
  obtain ⟨φ,_,hφ,eq⟩ := r.data.realization.identify (a := c.state (u s))
    (by rw [add_zero]; exact (rep s hs).symm) tr
  refine ⟨φ,_,hφ,mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    ⟨Iio (t+1), Iio_mem_nhds (lt_add_one t), fun _ h => ⟨h.2,h.1⟩⟩,?_⟩
  intro j hj
  apply c.coord_injective
  exact (rep _ (add_pos_of_nonneg_of_pos hj.1 hs)).trans
    ((congrArg u (add_comm j s)).trans (eq j hj).symm)

end Analysis

theorem NormalizedPath.geometric (path : c.NormalizedPath u) :
    c.model.Solution (c.state ∘ u) (Ioi 0) := by
  apply Model.Solution.locality c.smooth_local
  intro t ht
  have pos := half_pos (mem_Ioi.mp ht)
  have sub : Ico 0 (t+1) ⊆ Ici 0 := fun _ h => h.1
  have sol := solution_restrict r.criterion.cauchy (path.restart _ pos) sub
  have tr := r.criterion.cauchy.translate _ _ _ (-(t/2)) sol
  refine ⟨_,_,tr,mem_nhdsWithin_of_mem_nhds (Ico_mem_nhds ?_ ?_),?_⟩
  · linarith [mem_Ioi.mp ht]
  · linarith [mem_Ioi.mp ht]
  · intro s _
    simp only [Function.comp_apply, neg_add_cancel_right]

theorem NormalizedPath.smooth (path : c.NormalizedPath u) (i : κ) :
    ContDiffOn ℝ ∞ (fun z : ℝ × (Fin n → ℂ) => c.ev (a.e i z.2) (ι (u z.1)))
      (Ioi 0 ×ˢ (a.e i).source) :=
  r.strong_smooth path.strong i

namespace Analysis

include e in
/-- No group action, properness or quantitative higher estimates. -/
theorem long_time_little (initial : E) (adm : initial ∈ P.U)
    (z : c.energy initial = 0) :
    ∃ u : ℝ → E, u 0 = initial ∧ c.NormalizedPath u ∧
      ∀ v, v 0 = initial → (P.evolution ι log).Solution v (Ici 0) → EqOn u v (Ici 0) := by
  have ready := r.theory.ready
  have restart {T : ℝ} {v : ℝ → E} (init : v 0 = initial)
      (sol : (P.evolution ι log).Solution v (Ico 0 T)) (t : ℝ) (ht : t ∈ Ioo 0 T) :
      ∃ w, w 0 = v t ∧ (P.evolution ι log).Solution w (Ici 0) := by
    have state := r.interior_state sol (by rwa [init]) ht
    obtain ⟨φ,hφ,flow,_⟩ := r.long_time e (c.state (v t))
    exact ⟨c.coord ∘ φ, (congrArg c.coord hφ).trans state,
      r.data.realization.lift_on (uniqueDiffOn_Ici 0) flow⟩
  obtain ⟨w,init,sol⟩ := ready.global_of_interior (a := initial) adm restart
  exact ⟨w,init,r.normalized_path sol (by rwa [init]),
    fun _ hv sv => ready.unique_global sol sv (init.trans hv.symm)⟩

include e in
/-- An arbitrary admissible coordinate is first put in the energy gauge.
The solution has the requested initial metric, and the initial log
volume is unchanged. Only the potential changes by a constant. -/
theorem long_time_normalized (initial : E) (adm : initial ∈ P.U) :
    ∃ u : ℝ → E, u 0 = c.normalize initial ∧ c.NormalizedPath u ∧
      (∀ x, c.metric x (u 0) = c.metric x initial) ∧ log (u 0) = log initial ∧
      (∀ v, v 0 = u 0 → (P.evolution ι log).Solution v (Ici 0) → EqOn u v (Ici 0)) := by
  obtain ⟨u,init,path,unique⟩ := r.long_time_little e _ (r.geometry.normalize_mem adm)
    (r.geometry.energy_normalize adm)
  refine ⟨u,init,path,fun x => ?_,?_,fun v hv => unique v (hv.trans init)⟩
  · rw [init]
    exact r.geometry.metric_sub x initial _
  · rw [init]
    exact r.geometry.log_sub adm _

end Analysis
end PCF.Flow.CoverModel

