module

public import PCF.CkAlphaEstimate.VelocityNormalization
public import Kahler.Parabolic.ParabolicPatching
import Mathlib.Tactic.Linarith

/-! # Regularity through the last time slice

Chen–Zheng 5.38 — regularity through the last time slice.

Restart at the last state. Both derivatives there equal the velocity
of this state, so the joined path solves the strong equation on a
strictly longer closed interval. Its interior regularity restricts to
one-sided regularity of the original path at the right endpoint.
-/
@[expose] public section
namespace PCF.ParabolicTheory
open Kahler Parabolic Set
open scoped ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Operator E F}
  {I J : Set ℝ} {u v : ℝ → E} {T : ℝ}

namespace Operator

theorem Solution.congr (h : G.Solution u I) (eq : EqOn u v I) : G.Solution v I := by
  refine ⟨h.cont.congr eq.symm, fun t ht => ?_, fun t ht => ?_⟩
  · rw [← eq ht]
    exact h.adm ht
  · rw [← eq ht]
    exact (h.deriv _ ht).congr_of_mem (fun _ hs => congrArg G.ι (eq hs).symm) ht

theorem Solution.union (hi : G.Solution u I) (hj : G.Solution u J)
    (ci : IsClosed I) (cj : IsClosed J) : G.Solution u (I ∪ J) := by
  have strong {S : Set ℝ} (h : G.Solution u S) :
      Strong G.ι (fun _ => 0) (fun t => G.velocity (u t)) u S :=
    ⟨h.cont, fun t ht => by simpa using h.deriv t ht⟩
  have joined := (strong hi).union (strong hj) ci cj
  refine ⟨joined.cont, fun _ ht => ht.elim (hi.adm ·) (hj.adm ·), ?_⟩
  exact fun t ht => by simpa using joined.deriv t ht

/-- The new time window may be bounded or unbounded. Both restrictions of
the joined curve are retained, including the common value at the join. -/
theorem Solution.join_at {τ : ℝ} {I J : Set ℝ} (hu : G.Solution u (Icc 0 τ))
    (hv : G.Solution v I) (init : v 0 = u τ)
    (closed : IsClosed J) (right : J ⊆ Ici τ) (shift : MapsTo (-τ + ·) J I) :
    ∃ w, G.Solution w (Icc 0 τ ∪ J) ∧ EqOn u w (Icc 0 τ) ∧
      EqOn (fun t => v (-τ+t)) w J := by
  let w (t : ℝ) := if t ≤ τ then u t else v (-τ+t)
  have left : EqOn u w (Icc 0 τ) := fun _ ht => (ite_eq_left ht.2).symm
  have tail : EqOn (fun t => v (-τ+t)) w J := by
    intro t ht
    rcases (mem_Ici.mp (right ht)).eq_or_lt with rfl | lt
    · simpa [w] using init
    · exact (ite_eq_right lt.not_ge).symm
  exact ⟨w, (hu.congr left).union ((hv.translate shift).congr tail)
    isClosed_Icc closed, left, tail⟩

variable [CompleteSpace E]

/-- No uniform restart time or uniqueness assumption is used. -/
theorem Ready.extend_closed (h : G.Ready) (ht : 0 ≤ T) (hu : G.Solution u (Icc 0 T)) :
    ∃ S > T, ∃ w, G.Solution w (Icc 0 S) ∧ EqOn u w (Icc 0 T) := by
  obtain ⟨r, hr, δ, hδ, start⟩ := h.local_start (hu.adm (right_mem_Icc.mpr ht))
  obtain ⟨v, ini, sol⟩ := start _ (Metric.mem_ball_self hr)
  have shift : MapsTo (-T + ·) (Icc T (T+δ)) (Icc 0 δ) := by
    intro t hy
    constructor <;> linarith only [hy.1, hy.2]
  obtain ⟨w,joined,left,_⟩ := hu.join_at sol ini isClosed_Icc Icc_subset_Ici_self shift
  have longer := lt_add_of_pos_right T hδ
  rw [Icc_union_Icc_eq_Icc ht longer.le] at joined
  exact ⟨T+δ,longer,w,joined,left⟩

/-- Transfer an interior theorem on arbitrary compact time windows to
the interval (0,T], using only equality on the original closed window. -/
theorem Ready.smooth_through_end {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (h : G.Ready) (V : E → X → ℝ) (U : Set X)
    (interior_smooth : ∀ S > 0, ∀ z, G.Solution z (Icc 0 S) →
      ContDiffOn ℝ ∞ (fun p : ℝ × X => V (z p.1) p.2) (Ioo 0 S ×ˢ U))
    (ht : 0 ≤ T) (hu : G.Solution u (Icc 0 T)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × X => V (u p.1) p.2) (Ioc 0 T ×ˢ U) := by
  obtain ⟨S, hs, w, hw, eq⟩ := h.extend_closed ht hu
  have sub : Ioc (0:ℝ) T ⊆ Ioo 0 S := fun _ hy => ⟨hy.1, hy.2.trans_lt hs⟩
  exact ((interior_smooth S (ht.trans_lt hs) w hw).mono
    (prod_mono sub Subset.rfl)).congr fun p hp =>
      congrArg (fun a => V a p.2) (eq (Ioc_subset_Icc_self hp.1))

end Operator

namespace Higher
open ContinuationEstimates

section Model
variable {H M κ : Type*} [TopologicalSpace M] {d : Equation H M} {N : Norms H d.n}

/-- The geometric identifications needed when restarting a Banach-space
solution. In particular the identification with the geometric solution
predicate must hold on the restarted interval as well. Only continuity
of the two zeroth-order observables is needed to bound them by compactness. -/
structure PathMap (G : Operator E F) (d : Equation H M) (N : Norms H d.n) where
  state : E → H
  solution : ∀ S > 0, ∀ w, G.Solution w (Icc 0 S) →
    d.solution (state ∘ w) (Icc 0 S)
  density : ContinuousOn (fun z : E × M => d.F (state z.1) z.2) (G.U ×ˢ univ)
  potential : ContinuousOn (fun y => N.potential N.α (state y)) G.U

/-- Pointwise identification in the weak target space of the evolution. -/
structure Correspondence (G : Operator E F) (d : Equation H M) (N : Norms H d.n)
    (V D Q : H → M → ℝ) extends PathMap G d N where
  ev : M → F →L[ℝ] ℝ
  value : ∀ y ∈ G.U, ∀ x, ev x (G.ι y) = V (state y) x
  rate : ∀ y ∈ G.U, ∀ x, ev x (G.velocity y) = D (state y) x - Q (state y) x

variable {V D Q : H → M → ℝ}

theorem Correspondence.law (c : Correspondence G d N V D Q)
    (hu : G.Solution u (Icc 0 T)) (t : ℝ) (ht : t ∈ Ioo 0 T) (x : M) :
    HasDerivAt (fun r => V ((c.state ∘ u) r) x)
      (D ((c.state ∘ u) t) x - Q ((c.state ∘ u) t) x) t := by
  have nh := Icc_mem_nhds ht.1 ht.2
  have h := (hu.deriv t (Ioo_subset_Icc_self ht)).hasDerivAt nh
  have e := (c.ev x).hasFDerivAt.comp_hasDerivAt t h
  rw [c.rate _ (hu.adm (Ioo_subset_Icc_self ht))] at e
  exact e.congr_of_eventuallyEq (Filter.Eventually.mono nh fun _ hs =>
    (c.value _ (hu.adm hs) x).symm)

variable [CompactSpace M] {size : ℕ → H → ℝ} {e : H → ℝ}
  {Z Y : ℕ → Type*}
  [∀ j, NormedAddCommGroup (Z j)] [∀ j, NormedSpace ℝ (Z j)] [∀ j, CompleteSpace (Z j)]
  [∀ j, NormedAddCommGroup (Y j)] [∀ j, NormedSpace ℝ (Y j)] [∀ j, CompleteSpace (Y j)]

theorem PathMap.bounds (c : PathMap G d N) {z : ℝ → E} {S : ℝ}
    (hz : G.Solution z (Icc 0 S)) :
    ∃ B A : ℝ, (∀ t ∈ Ico 0 (0+S), ∀ x, |d.F ((c.state ∘ z) t) x| ≤ B) ∧
      ∀ t ∈ Ico 0 (0+S), N.potential N.α ((c.state ∘ z) t) ≤ A := by
  have hd : ContinuousOn (fun p : ℝ × M => d.F (c.state (z p.1)) p.2) (Icc 0 S ×ˢ univ) :=
    c.density.comp (hz.cont.prodMap continuousOn_id) (fun _ hp => ⟨hz.adm hp.1, mem_univ _⟩)
  obtain ⟨B, bound⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hd
  obtain ⟨A, pot⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (c.potential.comp hz.cont hz.adm)
  have hf (t) (ht : t ∈ Ico 0 (0+S)) (x : M) : |d.F ((c.state ∘ z) t) x| ≤ B := by
    rw [zero_add] at ht
    exact bound (t,x) ⟨Ico_subset_Icc_self ht, mem_univ _⟩
  have ha (t) (ht : t ∈ Ico 0 (0+S)) : N.potential N.α ((c.state ∘ z) t) ≤ A := by
    rw [zero_add] at ht
    exact (le_abs_self _).trans (pot _ (Ico_subset_Icc_self ht))
  exact ⟨B, A, hf, ha⟩

/-- The density bound and the C²⁺ᵅ budget on the longer interval may
depend on the particular extended solution. The qualitative conclusion
needs no common bound or extra derivative estimate at the join. -/
theorem Patches.endpoint [CompleteSpace E] (w : Patches κ d N size e) (s : Spectrum d N e)
    (ell : Elliptic d.n N.α) (par : Parabolic d.n N.α)
    (b : Realization Z Y w.u N.α V D Q) (c : Correspondence G d N V D Q)
    (π : Point d.n → M) (U : Set (Point d.n))
    (evaluate : ∀ j : ℕ, ContDiffOn ℝ j (fun z : Z j × Point d.n => b.ev j (π z.2) z.1)
      (univ ×ˢ U))
    (ready : G.Ready) (ht : 0 ≤ T) (hu : G.Solution u (Icc 0 T)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × Point d.n => V (c.state (u z.1)) (π z.2)) (Ioc 0 T ×ˢ U) := by
  refine ready.smooth_through_end (fun a y => V (c.state a) (π y)) U ?_ ht hu
  intro S hs z hz
  obtain ⟨_, _, hf, ha⟩ := c.toPathMap.bounds hz
  have inner := w.spacetime s ell par b π U evaluate hs (c.solution S hs z hz)
    (r := 0) (by rw [zero_add]; exact Ico_subset_Icc_self) hf ha
    (by rw [zero_add]; exact c.law hz)
  rw [zero_add] at inner
  exact inner

end Model

namespace ChartNorms
open MeasureTheory

variable {H M κ : Type*} [MetricSpace M] {n : ℕ} {a : ComplexCover (Fin n) κ M}
  {Z Y : ℕ → Type*}
  [∀ j, NormedAddCommGroup (Z j)] [∀ j, NormedSpace ℝ (Z j)] [∀ j, CompleteSpace (Z j)]
  [∀ j, NormedAddCommGroup (Y j)] [∀ j, NormedSpace ℝ (Y j)] [∀ j, CompleteSpace (Y j)]
  {c : CoverFamily a H} {N : Norms H n} {size : ℕ → H → ℝ} {e : H → ℝ}
  (h : ChartNorms c N size e)
  {P : H → M → ℝ} {dP : ∀ h i, ContDiffOn ℝ 1 (P h ∘ a.e i) (a.e i).source}
  [Fintype κ] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [Nonempty M]
  (o : M) (w : a.Partition) (ν : Measure (Point n)) [ν.IsAddHaarMeasure]
  (hp : UniformMovingPoincare (c.b.energyFamily w ν))
  (hs : UniformMovingSobolev n (c.b.energyFamily w ν))
  (ell : Elliptic n N.α) (par : Parabolic n N.α)
  {m : ℝ} [CompleteSpace E] (p : PathMap G (c.equation P (c.solves dP m)) N)

include h hp hs ell par

theorem centered_endpoint (b : Realization Z Y (fun z => (c.u z).v) N.α
    (CoverFamily.centeredP c.φ o) (CoverFamily.centeredP c.F o)
    (fun z x => P z o - P z x))
    (i : κ) (evaluate : ∀ j : ℕ, ContDiffOn ℝ j
      (fun z : Z j × Point n => b.ev j (a.e i z.2) z.1) (univ ×ˢ (a.e i).source))
    (ready : G.Ready) (ht : 0 ≤ T) (hu : G.Solution u (Icc 0 T)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × Point n =>
      c.φ (p.state (u z.1)) (a.e i z.2) - c.φ (p.state (u z.1)) o)
      (Ioc 0 T ×ˢ (a.e i).source) := by
  refine ready.smooth_through_end
    (fun y x => c.φ (p.state y) (a.e i x) - c.φ (p.state y) o) _ ?_ ht hu
  intro S hS z hz
  obtain ⟨_, _, hf, ha⟩ := p.bounds hz
  have inner := h.centered_spacetime (dP := dP) (m := m) o w ν hp hs ell par b i evaluate
    hS (p.solution S hS z hz) (r := 0) (by rw [zero_add]; exact Ico_subset_Icc_self) hf ha
  rw [zero_add] at inner
  exact inner

include o in
theorem normalized_endpoint (b : Realization Z Y (fun z => (c.u z).v) N.α
    c.φ c.F (fun z x => -P z x))
    (i : κ) (evaluate : ∀ j : ℕ, ContDiffOn ℝ j
      (fun z : Z j × Point n => b.ev j (a.e i z.2) z.1) (univ ×ˢ (a.e i).source))
    (norm : ∀ S > 0, ∀ z, G.Solution z (Icc 0 S) → ∀ t ∈ Ioo 0 S,
      ∃ v : (c.path dP (p.state ∘ z)).At t m, v.offset = 0)
    (ready : G.Ready) (ht : 0 ≤ T) (hu : G.Solution u (Icc 0 T)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × Point n => c.φ (p.state (u z.1)) (a.e i z.2))
      (Ioc 0 T ×ˢ (a.e i).source) := by
  refine ready.smooth_through_end (fun y x => c.φ (p.state y) (a.e i x)) _ ?_ ht hu
  intro S hS z hz
  obtain ⟨_, _, hf, ha⟩ := p.bounds hz
  have inner := h.normalized_spacetime (dP := dP) (m := m) o w ν hp hs ell par b i evaluate
    hS (p.solution S hS z hz) (r := 0) (by rw [zero_add]; exact Ico_subset_Icc_self) hf ha
    (by rw [zero_add]; exact norm S hS z hz)
  rw [zero_add] at inner
  exact inner

end ChartNorms
end Higher
end PCF.ParabolicTheory
