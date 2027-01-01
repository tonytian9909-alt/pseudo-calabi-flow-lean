module

public import PCF.ShortTime.ChangeGauge
public import PCF.ShortTime.GlobalRestart

/-! # Pressure gauges along global strong solutions

The additive correction is integrated only up to the time of evaluation.
Neither pressure is required to have a global bound or an integrable tail.
Uniqueness in one gauge suffices to identify both global solutions.
-/
@[expose] public section
namespace PCF.ParabolicTheory
open Set Filter
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {G J : Operator E F}
  {u v : ℝ → E}

private theorem initial_nhds (t : ℝ) : Icc 0 (t+1) ∈ 𝓝[Ici 0] t :=
  inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (lt_add_one t)))

/-- A path solves the global equation if it solves it on every closed
initial interval. At zero this recovers the right derivative. -/
theorem Operator.Solution.of_closed_initial
    (h : ∀ T : ℝ, 0 < T → G.Solution u (Icc 0 T)) : G.Solution u (Ici 0) := by
  have mem {t : ℝ} (ht : t ∈ Ici 0) : t ∈ Icc 0 (t+1) := ⟨ht,(lt_add_one t).le⟩
  have sol {t : ℝ} (ht : t ∈ Ici 0) := h (t+1) (lt_of_le_of_lt ht (lt_add_one t))
  exact ⟨fun t ht => ((sol ht).cont t (mem ht)).mono_of_mem_nhdsWithin (initial_nhds t),
    fun _ ht => (sol ht).adm (mem ht),
    fun t ht => ((sol ht).deriv t (mem ht)).mono_of_mem_nhdsWithin (initial_nhds t)⟩

namespace ChangeGauge
variable (d : ChangeGauge G J)

theorem transfer_global (s : G.Solution u (Ici 0)) : J.Solution (d.adjust u) (Ici 0) :=
  .of_closed_initial fun _ _ => d.transfer (s.restrict Icc_subset_Ici_self)

/-- The correction to the potential is the time primitive of the
pressure difference with the source pressure taken first. -/
theorem scalar_deriv (s : G.Solution u (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (Energy.total (d.correction ∘ u)) (d.correction (u t)) (Ici 0) t := by
  have cj : ContinuousOn J.P G.U := d.domain ▸ d.target.continuous
  have cc : ContinuousOn (d.correction ∘ u) (Ici 0) :=
    (d.read.continuous.comp_continuousOn (d.source.continuous.sub cj)).comp s.cont s.adm
  have mem : t ∈ Icc 0 (t+1) := ⟨ht,(lt_add_one t).le⟩
  exact (Energy.total_deriv (cc.mono Icc_subset_Ici_self) mem).mono_of_mem_nhdsWithin
    (initial_nhds t)

theorem adjust_density {t : ℝ} (ht : u t ∈ G.U) : J.H (d.adjust u t) = G.H (u t) :=
  (d.target.density _ (d.domain.symm ▸ ht) _).trans (d.log ht)

/-- Only the history on the forward half-line enters the correction. -/
theorem adjust_congr (h : EqOn u v (Ici 0)) : EqOn (d.adjust u) (d.adjust v) (Ici 0) := by
  intro t ht
  have same : Energy.total (d.correction ∘ u) t = Energy.total (d.correction ∘ v) t := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht]
    exact fun _ hr => congrArg d.correction (h hr.1)
  rw [adjust,adjust,h ht,same]

theorem round_trip_global (hu : MapsTo u (Ici 0) G.U) :
    EqOn (d.symm.adjust (d.adjust u)) u (Ici 0) :=
  fun _ ht => d.round_trip (fun _ hr => hu hr.1) ht

/-- Coordinates of the same solution can be compared in either gauge.
This assertion uses admissibility only, including for a rough initial value. -/
theorem adjust_eq_iff (hu : MapsTo u (Ici 0) G.U) (hv : MapsTo v (Ici 0) J.U) :
    EqOn (d.adjust u) v (Ici 0) ↔ EqOn u (d.symm.adjust v) (Ici 0) :=
  ⟨fun h => (d.round_trip_global hu).symm.trans (d.symm.adjust_congr h),
   fun h => (d.adjust_congr h).trans (d.symm.round_trip_global hv)⟩

/-- A prescribed solution with uniqueness in the source gauge determines
every solution of the target equation with the same initial value. -/
theorem transfer_unique (s : G.Solution u (Ici 0))
    (uniq : ∀ w, w 0 = u 0 → G.Solution w (Ici 0) → EqOn u w (Ici 0))
    (r : J.Solution v (Ici 0)) (e : u 0 = v 0) :
    EqOn (d.adjust u) v (Ici 0) :=
  (d.adjust_eq_iff s.adm r.adm).mpr
    (uniq _ ((d.symm.initial v).trans e.symm) (d.symm.transfer_global r))

theorem agreement (h : G.Ready) (s : G.Solution u (Ici 0)) (r : J.Solution v (Ici 0))
    (e : u 0 = v 0) : EqOn (d.adjust u) v (Ici 0) :=
  d.transfer_unique s (fun _ eq sol => h.unique_global s sol eq.symm) r e

theorem scalar_shift (h : G.Ready) (s : G.Solution u (Ici 0)) (r : J.Solution v (Ici 0))
    (e : u 0 = v 0) {t : ℝ} (ht : 0 ≤ t) :
    v t = u t + Energy.total (d.correction ∘ u) t • d.one :=
  (d.agreement h s r e ht).symm

include d in
theorem density_eq (h : G.Ready) (s : G.Solution u (Ici 0)) (r : J.Solution v (Ici 0))
    (e : u 0 = v 0) {t : ℝ} (ht : 0 ≤ t) : J.H (v t) = G.H (u t) := by
  rw [← d.agreement h s r e ht]
  exact d.adjust_density (s.adm ht)

end ChangeGauge
end PCF.ParabolicTheory
