module

public import PCF.Stability.FixedNeighborhood
import Mathlib.Tactic.Linarith

/-! # Chen–Zheng stability without a prior choice of representatives

Once the reference is stationary, the orthogonality in the compact
spectral test suffices even in the presence of holomorphic vector fields.
No rigidity or properness hypothesis enters the local statement.
-/
@[expose] public section
namespace PCF.Flow.ParabolicTheory
open Set Filter PCF.ParabolicTheory.Stability
open scoped Topology

variable {H X E F V Z : Type*} {m : Model H X} {q : Observables H X}
  {err : Errors H} {l : H}

/-- A one-sided window behind each late time, extended for one more
step, transfers the uniform estimates to the entire tail. -/
theorem geometry_of_windows {U : Set H} {τ : ℝ} {ψ : ℝ → H}
    (ht : 0 < τ) (geo : UniformGeometry q (interiorStates m U τ))
    (sol : m.Solution ψ (Ici 0)) (into : MapsTo ψ (Ici 0) U) :
    UniformGeometry q (ψ '' Ici (2*τ)) := by
  have sub : ψ '' Ici (2*τ) ⊆ interiorStates m U τ := by
    rintro _ ⟨t,ht',rfl⟩
    change 2*τ ≤ t at ht'
    have inc : Ico (t-τ) (t-τ+2*τ) ⊆ Ici 0 :=
      fun u hu => show 0 ≤ u by linarith [hu.1]
    exact ⟨ψ,_,t-τ,t,sol,⟨by linarith,by linarith⟩,inc,fun _ h => into (inc h),rfl⟩
  constructor
  · intro k
    obtain ⟨B,h⟩ := geo.1 k
    exact ⟨B,fun v hv => h v (sub hv)⟩
  · obtain ⟨L,h⟩ := geo.2
    exact ⟨L,fun v hv => h v (sub hv)⟩

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [FirstCountableTopology H] [TopologicalSpace X] [CompactSpace X]
  {A : PCF.ParabolicTheory.Operator E F}

/-- The same fixed-coordinate neighbourhood works for all positive
times and for the limiting state. The solution need only be given on
the forward half-line. -/
theorem LocalSpectrum.stability
    (r : Realization m A) (th : A.Theory) (c : ContinuationEstimates.Cauchy m.criterionEquation)
    (smooth : FromDensity m q) (vel : SpeedFromDensity m q)
    (stationary : ∀ x, speed m l x = 0) (ev : Continuous r.ev)
    (faithful : Function.Injective m.potential)
    (top : Topology.IsInducing r.coord) (limits : Limits m q err) (cmp : Comparison m q err)
    (a : LocalSpectrum V Z m q r.coord l) (crit : IsCscK m q l) (zero : q.diss l = 0) :
    ∃ τ : ℝ, 0 < τ ∧ ∃ γ : ℝ, 0 < γ ∧ ∀ η : ℝ, 0 < η →
      ∃ ε : ℝ, 0 < ε ∧ ∀ ψ, m.Solution ψ (Ici 0) → distanceAt r.coord l (ψ 0) ≤ ε →
        (∀ t, 0 ≤ t → distanceAt r.coord l (ψ t) < η) ∧
        Damped (q.diss ∘ ψ) τ γ ∧
        ∃ y, IsCscK m q y ∧ distanceAt r.coord l y < η ∧ TailRate err ψ y (2*τ) := by
  let : T2Space H := T2Space.of_injective_continuous r.data.left.injective top.continuous
  obtain ⟨τ,ht,finite,R,hr,geo,hk,_,diss,obs,_,interp,⟨b⟩⟩ :=
    a.window r th c smooth vel stationary ev top limits
  obtain ⟨γ,hγ,trap⟩ := b.fixed_neighborhood r ev top faithful c ht finite hr hk
    subset_closure obs diss interp crit zero
  refine ⟨τ,ht,γ,hγ,fun η he => ?_⟩
  obtain ⟨ε,B,hε,_,control⟩ := trap _ (half_pos he)
  refine ⟨ε,hε,fun ψ sol small => ?_⟩
  obtain ⟨stay,nn,decay,v⟩ := control ψ sol small
  have uniform := geometry_of_windows ht geo sol (fun _ h => (stay _ h).2)
  obtain ⟨y,hy,_,rate,u,hu,lim⟩ := limits.convergence_of_geometry cmp ht sol uniform v
    (decay.tendsto hγ nn)
  have dist : Continuous (distanceAt r.coord l) := (top.continuous.sub continuous_const).norm
  have near : distanceAt r.coord l y ≤ η/2 :=
    le_of_tendsto (dist.continuousAt.tendsto.comp lim)
      ((hu.eventually (eventually_ge_atTop 0)).mono (fun _ h => (stay _ h).1.le))
  exact ⟨fun t h => (stay t h).1.trans (half_lt_self he),decay,
    y,hy,near.trans_lt (half_lt_self he),rate⟩

end PCF.Flow.ParabolicTheory
