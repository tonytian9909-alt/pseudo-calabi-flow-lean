module

public import PCF.Stability.LocalDamping
public import PCF.Stability.ChartSmallness
public import PCF.Stability.WindowInduction
import Mathlib.Tactic.Linarith

/-! # Stability on a fixed chart around a stationary solution

The one-step small ball is recovered from displacement in the ORIGINAL
coordinates. First choose the spectral gap on a compact smoothed family,
then a smaller ball on which the variation error can be absorbed.
The displacement budget is chosen only after the restart radius.
-/
@[expose] public section
namespace PCF.Flow.ParabolicTheory
open Set PCF.ParabolicTheory.Stability

variable {H X E F V Z : Type*} [TopologicalSpace H] [T2Space H]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace X] [CompactSpace X] {m : Model H X} {q : Observables H X}
  {A : PCF.ParabolicTheory.Operator E F} {K : Set H} {l : H} {τ R : ℝ}

/-- The radius and both decay constants are chosen before the solution.
The hypotheses concern the compact set and a single finite window. -/
theorem CompactGeometry.fixed_neighborhood (a : CompactGeometry V Z m q K)
    (r : Realization m A) (ev : Continuous r.ev) (top : Topology.IsInducing r.coord)
    (faithful : Function.Injective m.potential)
    (cauchy : ContinuationEstimates.Cauchy m.criterionEquation) (ht : 0 < τ)
    (finite : FiniteControl m (distanceAt r.coord l) τ)
    (hr : 0 < R) (compact : IsCompact K)
    (inside : interiorStates m {h | distanceAt r.coord l h < R} τ ⊆ K)
    (obs : ∀ x, ContinuousOn (fun h => m.potential h x) K)
    (diss : ContinuousOn q.diss K)
    (interp : ∃ L : ℝ, 0 < L ∧ ∀ h ∈ K, ∀ x, |speed m h x|^4 ≤ L * q.diss h)
    (crit : IsCscK m q l) (zero : q.diss l = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ η : ℝ, 0 < η → ∃ ε B : ℝ, 0 < ε ∧ 0 < B ∧
      ∀ ψ, m.Solution ψ (Ici 0) → distanceAt r.coord l (ψ 0) ≤ ε →
        (∀ t, 0 ≤ t → distanceAt r.coord l (ψ t) < η ∧ distanceAt r.coord l (ψ t) < R) ∧
        (∀ t, τ ≤ t → 0 ≤ q.diss (ψ t)) ∧ Damped (q.diss ∘ ψ) τ c ∧
        Speed (m.potential ∘ ψ) (speed m ∘ ψ) τ (c/4) B := by
  obtain ⟨c,hc,gap⟩ := a.spectrum.gap
  obtain ⟨b,hb,error⟩ := small_on_closed_at top compact.isClosed a.error
    (fun hk => a.zero l hk crit) hc
  refine ⟨c,hc,fun η he => ?_⟩
  obtain ⟨ρ,hρ,control⟩ := finite _ (lt_min he (lt_min hr hb))
  obtain ⟨d,hd,promote⟩ := small_on_compact_at compact obs top.continuous
    (l := l) (fun h eq => congrArg r.coord (faithful (funext eq))) hρ
  let B := d/2 * (c/4)
  have hB : 0 < B := mul_pos (half_pos hd) (by positivity)
  obtain ⟨L,hL,eval⟩ := interp
  obtain ⟨e,ee,initD⟩ := small_on_closed_at top compact.isClosed diss
    (l := l) (fun _ => zero) (show 0 < B^4/L by positivity)
  obtain ⟨f,hf,initP⟩ := r.small_potential ev l (half_pos hd)
  obtain ⟨δ,hδ,first⟩ := finite _ (lt_min ee hf)
  refine ⟨min ρ δ,B,lt_min hρ hδ,hB,?_⟩
  intro ψ sol initial
  have start := first ψ (solution_restrict cauchy sol (fun _ h => h.1))
    (initial.trans (min_le_right _ _)) τ ⟨ht.le,by linarith⟩
  have init (hk : ψ τ ∈ K) := initD _ hk (lt_min_iff.mp start).1.le
  have small := initP _ (lt_min_iff.mp start).2.le
  let P (t : ℝ) := distanceAt r.coord l (ψ t) ≤ ρ
  let Q (t : ℝ) := ψ t ∈ K ∧ a.defect (ψ t) ≤ c
  let S (t : ℝ) := distanceAt r.coord l (ψ t) < η ∧ distanceAt r.coord l (ψ t) < R
  have window (s : ℝ) (hs : 0 ≤ s) (hs' : P s) :
      (∀ t ∈ Ico s (s+2*τ), S t) ∧ (∀ t ∈ Ico (s+τ) (s+2*τ), Q t) := by
    have tr := solution_restrict cauchy (translate_global cauchy sol hs)
      (show Ico 0 (2*τ) ⊆ Ici 0 from fun _ h => h.1)
    have localBound := control _ tr (by rw [zero_add]; exact hs')
    have cap (t) (h : t ∈ Ico s (s+2*τ)) :
        distanceAt r.coord l (ψ t) < η ∧ distanceAt r.coord l (ψ t) < min R b := by
      simpa only [sub_add_cancel] using lt_min_iff.mp
        (localBound (t-s) ⟨sub_nonneg.mpr h.1,by linarith [h.2]⟩)
    refine ⟨fun t h => ⟨(cap _ h).1,(lt_min_iff.mp (cap _ h).2).1⟩,?_⟩
    intro t h
    have hk : ψ t ∈ K := inside ⟨ψ,_,s,t,sol,h,fun _ hu => hs.trans hu.1,
      fun _ hu => (lt_min_iff.mp (cap _ hu).2).1,rfl⟩
    exact ⟨hk,error _ hk (lt_min_iff.mp (cap t ⟨by linarith [h.1],h.2⟩).2).2.le⟩
  have improve (t : ℝ) (h : τ ≤ t) (hist : ∀ u ∈ Icc τ t, Q u) : P t :=
    (promote _ (hist _ (right_mem_Icc.mpr h)).1
      (a.stay_on gap sol ht h hc hist hL eval hd (init (hist _ (left_mem_Icc.mpr h)).1)
        small)).le
  obtain ⟨stay,good⟩ := propagate_windows (P := P) (Q := Q) (R := S) ht
    (initial.trans (min_le_left _ _)) window improve
  have damp : Damped (q.diss ∘ ψ) τ c := by
    have derivative (t) (h : τ ≤ t) :=
      a.derivative gap sol t (ht.trans_le h) (good t h).1 (good t h).2
    refine ⟨?_,fun t h => derivative t h.le⟩
    intro t h
    obtain ⟨_,der,_⟩ := derivative t h
    exact der.continuousAt.continuousWithinAt
  exact ⟨stay,fun t h => a.nonneg _ (good t h).1,damp,
    speed_of_fourth ht hc hB sol damp hL (init (good τ le_rfl).1)
      (fun t h => eval _ (good t h).1)⟩

end PCF.Flow.ParabolicTheory
