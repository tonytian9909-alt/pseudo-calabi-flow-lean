module

public import PCF.CkAlphaEstimate.SpeedClosure
public import PCF.CkAlphaEstimate.Regularity

/-! # Local geometric data in the coordinates of the short-time theory

The compact set used for the spectral argument is the closure of the
regularized windows in the chart topology. The time of those windows
comes from the equilibrium chart, after the reference point is chosen.
Pointwise velocity tests on the compact set suffice for arbitrary choices
of representatives along a trajectory.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow.ParabolicTheory
open Set PCF.ParabolicTheory.Stability

variable {H X E F G V Z : Type*} [Group G] [MulAction G H]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {m : Model H X} {q : Observables H X} {A : PCF.ParabolicTheory.Operator E F}
  {l : H} {K : Set H} {err : Errors H}

/-- An intermediate consequence of the uniform time-window estimate.
No C²ᵅ input on a ball in the weaker restart topology is needed. -/
def FromDensity (m : Model H X) (q : Observables H X) : Prop :=
  ∀ U, m.FBound U → ∀ τ, 0 < τ → UniformGeometry q (interiorStates m U τ)

theorem from_density [PseudoMetricSpace X] (c : CriterionInputs m)
    (tr : LCMA.TraceEstimate m.toFamily)
    (high : ContinuationEstimates.Higher m.criterionEquation c.norms q.size q.ellipticity) :
    FromDensity m q := by
  rintro U ⟨B,hb,hf⟩ τ ht
  obtain ⟨_,_,_,_,_,_,smooth⟩ := c.window tr high B hb
  obtain ⟨D,W,A,R,K,est⟩ := smooth (2*τ) τ ht (by linarith)
  have bound (x) (hx : x ∈ interiorStates m U τ) : c.controlled q D W A R K x := by
    obtain ⟨φ,I,s,t,sol,hw,sub,into,rfl⟩ := hx
    exact est φ I sol s sub (fun u hu => hf _ (into hu)) t hw
  exact ⟨fun k => ⟨K k,fun x hx => (bound x hx).2.2.2.2 k⟩,
    R, fun x hx => (bound x hx).2.2.2.1⟩

/-- A ball in the restart norm gives a uniform density bound by
continuity of the log determinant and compactness of the base. -/
theorem Realization.nearby [TopologicalSpace X] [CompactSpace X] (r : Realization m A)
    (th : A.Theory) (ev : Continuous r.ev) (l : H) :
    ∃ b > 0, m.FBound {h | distanceAt r.coord l h < b} := by
  have cont := th.log.continuousOn.continuousAt (th.op.mem_nhds (r.adm l))
  obtain ⟨b,hb,close⟩ := Metric.continuousAt_iff.mp cont 1 zero_lt_one
  obtain ⟨D,hD⟩ := isCompact_univ.exists_bound_of_continuousOn ev.continuousOn
  refine ⟨b,hb,max D 0 * (1 + ‖A.H (r.coord l)‖),
    mul_nonneg (le_max_right _ _) (add_nonneg zero_le_one (norm_nonneg _)),?_⟩
  intro h hh x
  have small : dist (r.coord h) (r.coord l) < b := by rw [dist_eq_norm]; exact hh
  have bound := norm_le_norm_sub_add (A.H (r.coord h)) (A.H (r.coord l))
  rw [← r.log, ← Real.norm_eq_abs]
  refine ((r.ev x).le_opNorm _).trans (mul_le_mul
    ((hD x (mem_univ _)).trans (le_max_left _ _)) ?_ (norm_nonneg _) (le_max_right _ _))
  exact bound.trans (add_le_add_left (by simpa only [dist_eq_norm] using (close small).le) _)

section Geometry
variable [TopologicalSpace H]

/-- A compact set in the strong chart controls both the potential and
the log density. Recover the latter on the entire orbit slice, then apply
the same interior regularization used at the reference point. -/
theorem Realization.recovery [TopologicalSpace X] [CompactSpace X]
    (r : Realization m A) (th : A.Theory) (ev : Continuous r.ev)
    (coord : Continuous r.coord) (fixed : m.OrbitDensity G)
    (smooth : FromDensity m q) (hc : IsCompact K) : Recovery G m q K := by
  have log : Continuous (A.H ∘ r.coord) := th.log.continuousOn.comp_continuous coord r.adm
  have pot : Continuous (fun p : H × X => r.ev p.2 (A.ι (r.coord p.1))) :=
    (ev.comp continuous_snd).clm_apply ((A.ι.continuous.comp coord).comp continuous_fst)
  have den : Continuous (fun p : H × X => r.ev p.2 (A.H (r.coord p.1))) :=
    (ev.comp continuous_snd).clm_apply (log.comp continuous_fst)
  obtain ⟨C,hC⟩ := (hc.prod isCompact_univ).exists_bound_of_continuousOn
    (pot.prodMk den).continuousOn
  have bound (h : H) (hh : h ∈ K) (x : X) :
      |m.potential h x| ≤ max 0 C ∧ |m.F h x| ≤ max 0 C := by
    have b := (hC (h,x) ⟨hh,mem_univ _⟩).trans (le_max_right 0 C)
    simpa only [Prod.norm_def,Real.norm_eq_abs,max_le_iff,r.potential,r.log] using b
  exact ⟨fun B => smooth _ (fixed K _ (le_max_left _ _) bound B)⟩

/-- Equivariance needed to change the representative at one time.
The proofs in the cover model use the velocity Poisson equation. -/
structure Equivariance (G : Type*) [Group G] [MulAction G H]
    (m : Model H X) (q : Observables H X) : Prop where
  pull : ∀ g : G, ∀ ψ, m.Solution ψ (Ici 0) → m.Solution (fun t => g • ψ t) (Ici 0)
  diss : ∀ g : G, ∀ h, q.diss (g • h) = q.diss h
  transport : ∀ h, ∀ g : G, ∀ x, ∃ y, speed m h x = speed m (g • h) y

/-- Estimates on a single regularized state. The scalar variation
uses the equation only on the given trajectory. -/
structure CompactGeometry (V Z : Type*)
    (m : Model H X) (q : Observables H X) (K : Set H) where
  defect : H → ℝ
  error : ContinuousOn defect K
  zero : ∀ h ∈ K, IsCscK m q h → defect h = 0
  rayleigh : Rayleigh (K × V) Z
  spectrum : rayleigh.Sequential
  test : K → V
  admissible : ∀ h, rayleigh.admissible (h,test h)
  energy : ∀ h, rayleigh.grad (h,test h) = q.diss h.val
  variation : ∀ ψ, m.Solution ψ (Ici 0) → ∀ t, 0 < t → ∀ inside : ψ t ∈ K,
    ∃ d, HasDerivAt (q.diss ∘ ψ) d t ∧
      ∃ w : PCF.ParabolicTheory.Stability.Variation d (rayleigh.pure (⟨ψ t,inside⟩,test ⟨ψ t,inside⟩)),
        |w.tensor| + |w.volume| ≤ defect (ψ t) * q.diss (ψ t)

namespace CompactGeometry
variable (a : CompactGeometry V Z m q K) (eqv : Equivariance G m q)

include a eqv in
/-- Freeze the representative before differentiating. The identity
of Dirichlet energies holds on the entire curve for this fixed g. -/
theorem variation_at (ψ : ℝ → H) (sol : m.Solution ψ (Ici 0)) (t : ℝ) (ht : 0 < t)
    (g : G) (inside : g • ψ t ∈ K) :
    ∃ d, HasDerivAt (q.diss ∘ ψ) d t ∧
      ∃ w : PCF.ParabolicTheory.Stability.Variation d (a.rayleigh.pure (⟨_,inside⟩,a.test ⟨g • ψ t,inside⟩)),
        |w.tensor| + |w.volume| ≤ a.defect (g • ψ t) * q.diss (ψ t) := by
  have h := a.variation _ (eqv.pull g ψ sol) t ht inside
  have same : q.diss ∘ (fun s => g • ψ s) = q.diss ∘ ψ := funext fun s => eqv.diss g (ψ s)
  rw [same, eqv.diss] at h
  exact h

include eqv

/-- No derivative of the chosen representative is needed, even for
continuity of the Dirichlet energy at the first positive time. -/
def along {τ : ℝ} (ht : 0 < τ) (ψ : ℝ → H) (sol : m.Solution ψ (Ici 0))
    (σ : ℝ → G) (inside : ∀ t, τ ≤ t → σ t • ψ t ∈ K) :
    DirichletData a.rayleigh (q.diss ∘ ψ) τ (fun t => a.defect (σ t • ψ t)) where
  test t := if h : τ ≤ t then (⟨_,inside t h⟩, a.test ⟨_,inside t h⟩)
    else (⟨_,inside τ le_rfl⟩, a.test ⟨_,inside τ le_rfl⟩)
  energy t h := by
    rw [dite_eq_left h]
    exact (a.energy ⟨_,inside t h⟩).trans (eqv.diss _ _)
  mean t h := by
    rw [dite_eq_left h.le]
    exact (a.admissible _).1
  futaki t h := by
    rw [dite_eq_left h.le]
    exact (a.admissible _).2
  continuous t h := by
    obtain ⟨_, derivative, _⟩ :=
      a.variation_at eqv ψ sol t (ht.trans_le h) (σ t) (inside t h)
    exact derivative.continuousAt.continuousWithinAt
  variation t h := by
    rw [dite_eq_left h.le]
    exact a.variation_at eqv ψ sol t (ht.trans h) (σ t) (inside t h.le)

omit [TopologicalSpace H] in
/-- The transport law comes from the fixed pullback of solutions and
is independent of the compact set used for interpolation. -/
theorem speed_bound
    (interpolate : ∃ C : ℝ, 0 < C ∧ ∀ h ∈ K, ∀ x, |speed m h x|^4 ≤ C * q.diss h) :
    ∃ C : ℝ, 0 < C ∧ ∀ h, ∀ g : G, g • h ∈ K →
    ∀ x, |speed m h x|^4 ≤ C * q.diss h := by
  obtain ⟨C, pos, bound⟩ := interpolate
  refine ⟨C, pos, fun h g hg x => ?_⟩
  obtain ⟨y, eq⟩ := eqv.transport h g x
  rw [eq, ← eqv.diss g h]
  exact bound _ hg y

end CompactGeometry

/-- Velocity derivatives are only needed on the actual time windows. -/
def SpeedFromDensity (m : Model H X) (q : Observables H X) : Prop :=
  ∀ U, m.FBound U → ∀ τ : ℝ, 0 < τ →
    ∃ C : ℝ, 0 < C ∧ ∀ h ∈ interiorStates m U τ, ∀ x, |speed m h x|^4 ≤ C * q.diss h

/-- Data at a cscK reference. The restart radius will be reduced
to bound the log density by continuity in the local chart. Compact-family estimates may depend on the
uniform smooth bounds on U, including the time allowed for smoothing. -/
structure LocalSpectrum (V Z : Type*)
    (m : Model H X) (q : Observables H X) (u : H → E) (l : H) where
  R : ℝ
  radius : 0 < R
  estimates : ∀ U, m.FBound U → ∀ τ, 0 < τ →
    let S := interiorStates m U τ
    UniformGeometry q S → IsCompact (closure S) → closure S ⊆ {h | distanceAt u l h ≤ R} →
    ContinuousOn q.diss (closure S) → Nonempty (CompactGeometry V Z m q (closure S))

/-- The critical point statements are separated from the analytic
estimates so that the same spectrum works for any proof of rigidity. -/
structure LocalGeometry (G V Z : Type*) [Group G] [MulAction G H]
    (m : Model H X) (q : Observables H X) (u : H → E) (l : H)
    extends LocalSpectrum V Z m q u l where
  minimal : ∀ h, distanceAt u l h ≤ R → m.mabuchi h ≤ m.mabuchi l → q.diss h = 0
  orbit : ∀ h, distanceAt u l h ≤ R → IsCscK m q h → ∃ g : G, g • h = l

/-- Data shared by the fixed-coordinate stability and orbit arguments.
The uniform geometry applies to actual smoothed windows. Continuity,
the spectral bound and the speed estimate extend to their closure. -/
theorem LocalSpectrum.window [CompleteSpace E] [TopologicalSpace X] [CompactSpace X]
    (r : Realization m A) (th : A.Theory) (c : ContinuationEstimates.Cauchy m.criterionEquation)
    (smooth : FromDensity m q) (vel : SpeedFromDensity m q) (stationary : ∀ x, speed m l x = 0)
    (ev : Continuous r.ev) (top : Topology.IsInducing r.coord) (limits : Limits m q err)
    (a : LocalSpectrum V Z m q r.coord l) :
    ∃ τ, 0 < τ ∧ FiniteControl m (distanceAt r.coord l) τ ∧ ∃ R, 0 < R ∧
      let U := interiorStates m {h | distanceAt r.coord l h < R} τ
      let K := closure U
      UniformGeometry q U ∧ IsCompact K ∧ K ⊆ {h | distanceAt r.coord l h ≤ a.R} ∧
      ContinuousOn q.diss K ∧ (∀ x, ContinuousOn (fun h => m.potential h x) K) ∧
      (∀ h ∈ K, q.diss h = 0 → IsCscK m q h) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ h ∈ K, ∀ x, |speed m h x|^4 ≤ C * q.diss h) ∧
      Nonempty (CompactGeometry V Z m q K) := by
  let : T2Space H := T2Space.of_injective_continuous r.data.left.injective top.continuous
  obtain ⟨τ, ht, finite⟩ := r.finite_at th c stationary
  obtain ⟨b, hb, B, hB, hf⟩ := r.nearby th ev l
  let R := min a.R b
  let U := interiorStates m {h | distanceAt r.coord l h < R} τ
  have cap : m.FBound {h | distanceAt r.coord l h < R} :=
    ⟨B,hB,fun h hh => hf h (lt_of_lt_of_le hh (min_le_right a.R b))⟩
  have geo : UniformGeometry q U := smooth _ cap τ ht
  obtain ⟨C,hC,v⟩ := vel _ cap τ ht
  obtain ⟨L, compact, sub, cont, obs, zero⟩ := limits.extract U (regular_region ht) geo
  have subset : closure U ⊆ L := closure_minimal sub compact.isClosed
  have hc := compact.of_isClosed_subset isClosed_closure subset
  have near : closure U ⊆ {h | distanceAt r.coord l h ≤ a.R} := by
    have dist : Continuous (distanceAt r.coord l) := (top.continuous.sub continuous_const).norm
    apply closure_minimal _ (isClosed_le dist continuous_const)
    rintro _ ⟨ψ, _, s, t, _, h, _, into, rfl⟩
    have mem : t ∈ Ico s (s+2*τ) := ⟨(le_add_of_nonneg_right ht.le).trans h.1, h.2⟩
    exact le_trans (le_of_lt (into mem)) (min_le_left _ _)
  obtain ⟨b⟩ := a.estimates _ cap τ ht geo
    hc near (cont.mono subset)
  exact ⟨τ,ht,finite,R,lt_min a.radius hb,geo,hc,near,cont.mono subset,
    fun x => (obs x).mono subset,fun h hh => zero h (subset hh),
    ⟨C,hC,r.speed_closure th top.continuous (cont.mono subset) v⟩,⟨b⟩⟩

/-- Use the closure of the actual smoothed family. The larger compact
enclosure furnished by `Limits` need not have the same geometric bounds. -/
theorem LocalGeometry.reference [CompleteSpace E] [TopologicalSpace X] [CompactSpace X]
    (r : Realization m A)
    (th : A.Theory) (c : ContinuationEstimates.Cauchy m.criterionEquation)
    (invariant : ∀ g : G, ∀ h, m.mabuchi (g • h) = m.mabuchi h)
    (energy : Continuous m.mabuchi)
    (action : ∀ g : G, Continuous (fun h : H => g • h))
    (smooth : FromDensity m q) (vel : SpeedFromDensity m q) (stationary : ∀ x, speed m l x = 0)
    (ev : Continuous r.ev) (fixed : m.OrbitDensity G)
    (top : Topology.IsInducing r.coord) (limits : Limits m q err)
    (eqv : Equivariance G m q)
    (a : LocalGeometry G V Z m q r.coord l) : Nonempty (Reference G V Z m q l) := by
  obtain ⟨τ,ht,finite,R,hR,_,hc,near,_,_,zero,interp,⟨b⟩⟩ :=
    a.toLocalSpectrum.window r th c smooth vel stationary ev top limits
  let U := interiorStates m {h | distanceAt r.coord l h < R} τ
  have critical (h : H) (hh : h ∈ closure U) (low : m.mabuchi h ≤ m.mabuchi l) :=
    zero h hh (a.minimal h (near hh) low)
  exact ⟨⟨distanceAt r.coord l, distanceAt_self _ _, τ, ht, finite, R, hR,
    closure U, subset_closure, b.defect,
    basin_of_chart r.coord top hc energy action invariant critical
      (fun h hh => a.orbit h (near hh)) b.error b.zero,
    b.rayleigh, b.spectrum, fun ψ sol σ inside => ⟨b.along eqv ht ψ sol σ inside⟩,
    CompactGeometry.speed_bound eqv interp,
    r.recovery th ev top.continuous fixed smooth hc⟩⟩

end Geometry

/-- Supply the topology, clocks, finite-time bounds and restart basins
from the very same Banach coordinates used to construct the local flow. -/
def StrongInputs.of_geometry [CompleteSpace E] [TopologicalSpace X] [CompactSpace X]
    (r : Realization m A) (th : A.Theory)
    (c : ContinuationEstimates.Cauchy m.criterionEquation)
    (smooth : FromDensity m q) (vel : SpeedFromDensity m q)
    (stationary : ∀ l, IsCscK m q l → ∀ x, speed m l x = 0)
    (ev : Continuous r.ev) (fixed : m.OrbitDensity G)
    (energy : letI := TopologicalSpace.induced r.coord inferInstance; Continuous m.mabuchi)
    (action : letI := TopologicalSpace.induced r.coord inferInstance;
      ∀ g : G, Continuous (fun h : H => g • h))
    (limits : letI := TopologicalSpace.induced r.coord inferInstance; Limits m q err)
    (compare : Comparison m q err)
    (eqv : Equivariance G m q)
    (geo : letI := TopologicalSpace.induced r.coord inferInstance;
      ∀ l, IsCscK m q l → Nonempty (LocalGeometry G V Z m q r.coord l)) :
    (∀ g : G, ∀ h, m.mabuchi (g • h) = m.mabuchi h) → StrongInputs G V Z m q err := by
  intro invariant
  letI := TopologicalSpace.induced r.coord inferInstance
  refine StrongInputs.of_chart r.coord limits (fun l hl => ?_) compare
  obtain ⟨a⟩ := geo l hl
  exact a.reference r th c invariant energy action smooth vel (stationary l hl) ev fixed
    (.induced r.coord) limits eqv

end PCF.Flow.ParabolicTheory
