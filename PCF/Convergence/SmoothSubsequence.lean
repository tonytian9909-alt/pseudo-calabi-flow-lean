module

public import PCF.Convergence.ReferenceState
import Mathlib.Tactic.Linarith

/-! # Smooth subsequences from regular windows

The strong topology used by the local chart is supplied as explicit data.
It is independent of the d₁ pseudometric used for properness. We use the
same compactness of regular sets and continuity of the dissipation as in
the local theorem, both before and after choosing a cscK reference.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow.ParabolicTheory
open Set Filter
open scoped Topology

variable {G H X V Z : Type*} [Group G] [MulAction G H]
  {m : Model H X} {q : Observables H X} {err : Errors H} {φ : ℝ → H}

/-- Small dissipation has a cscK subsequential limit on a regular set.
This uses no conversion from log-volume control to Hölder convergence. -/
theorem Limits.cluster [TopologicalSpace H] [FirstCountableTopology H]
    (limits : Limits m q err) {U : Set H} (inside : U ⊆ regular m)
    (reg : UniformGeometry q U) (u : ℕ → H) (hu : ∀ j, u j ∈ U)
    (diss : Tendsto (q.diss ∘ u) atTop (𝓝 0)) :
    ∃ l, IsCscK m q l ∧ ∃ κ : ℕ → ℕ, StrictMono κ ∧ Tendsto (u ∘ κ) atTop (𝓝 l) := by
  obtain ⟨L, compact, sub, hd, _, zero⟩ := limits.extract _ inside reg
  obtain ⟨l, hl, κ, hκ, conv⟩ := compact.tendsto_subseq (fun j => sub (hu j))
  have h : Tendsto (u ∘ κ) atTop (𝓝[L] l) :=
    tendsto_nhdsWithin_iff.mpr ⟨conv, Eventually.of_forall fun j => sub (hu (κ j))⟩
  have z : q.diss l = 0 :=
    tendsto_nhds_unique ((hd l hl).tendsto.comp h) (diss.comp hκ.tendsto_atTop)
  exact ⟨l, zero _ hl z, κ, hκ, conv⟩

/-- Extract the times without assuming an estimate of the Calabi energy
by the Dirichlet energy. The latter already has a continuous extension on
the compact regular families used in Limits. -/
theorem sample (law : External.EnergyDissipation m q.diss)
    (nn : ∀ h, 0 ≤ q.diss h) (sol : m.Solution φ (Ici 0))
    (lower : ∃ b, ∀ t : ℝ, 0 ≤ t → b ≤ m.mabuchi (φ t)) :
    ∃ τ : ℕ → ℝ, (∀ j : ℕ, (j : ℝ) + 3/2 ≤ τ j ∧ τ j < (j : ℝ) + 2) ∧
      Tendsto (fun j => q.diss (φ (τ j))) atTop (𝓝 0) := by
  refine dissipation_times (m.mabuchi ∘ φ) (q.diss ∘ φ) ?_ ?_ (fun _ _ => nn _) lower
  · intro t ht
    have c := (law φ _ sol 0 (t+1) Icc_subset_Ici_self).1
    have h : t < t + 1 := lt_add_one t
    apply (c t ⟨ht, h.le⟩).mono_of_mem_nhdsWithin
    exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds h))
  · intro t ht
    exact (law φ _ sol 0 (t+1) Icc_subset_Ici_self).2 t ⟨ht, lt_add_one t⟩

/-- Spatial and local analytic hypotheses in their own topology. For
instance, choose a topology controlling C²ᵝ for the fixed exponent β
of the local chart. No relationship with d₁ is used. -/
structure StrongInputs (G V Z : Type*) [Group G] [MulAction G H]
    (m : Model H X) (q : Observables H X) (err : Errors H) where
  topology : TopologicalSpace H
  countable : @FirstCountableTopology H topology
  limits : letI := topology; Limits m q err
  references : letI := topology; ∀ l, IsCscK m q l → Nonempty (Reference G V Z m q l)
  compare : Comparison m q err

/-- Invariance at the sampling times follows by differentiating
Mabuchi invariance along the two solutions. Only positive times enter. -/
theorem dissipation_pull (law : External.EnergyDissipation m q.diss)
    (sol : m.Solution φ (Ici 0)) (g : G)
    (pull : m.Solution (fun t => g • φ t) (Ici 0))
    (inv : ∀ h, m.mabuchi (g • h) = m.mabuchi h)
    {t : ℝ} (ht : 0 < t) : q.diss (g • φ t) = q.diss (φ t) := by
  have original := (law φ _ sol 0 (t+1) Icc_subset_Ici_self).2 t ⟨ht, lt_add_one t⟩
  have moved := (law _ _ pull 0 (t+1) Icc_subset_Ici_self).2 t ⟨ht, lt_add_one t⟩
  have e : m.mabuchi ∘ (fun r => g • φ r) = m.mabuchi ∘ φ := funext fun _ => inv _
  rw [e] at moved
  exact neg_injective (moved.unique original)


/-- Properness is only one way to find such a family of regular windows.
One sample close to the critical orbit suffices. Its gauge is then absorbed
into the later gauges, so we never need a uniform Cᵏ bound on them. -/
theorem StrongInputs.regular_windows (a : StrongInputs G V Z m q err)
    (c : ContinuationEstimates.Cauchy m.criterionEquation)
    (law : External.EnergyDissipation m q.diss) (nn : ∀ h, 0 ≤ q.diss h)
    (pull : ∀ g : G, ∀ ψ, m.Solution ψ (Ici 0) → m.Solution (fun t => g • ψ t) (Ici 0))
    (inv : ∀ g : G, ∀ h, m.mabuchi (g • h) = m.mabuchi h)
    (bounded : ∀ h, ∃ B, ∀ x, |m.potential h x| ≤ B)
    (sol : m.Solution φ (Ici 0))
    (lower : ∃ b, ∀ t : ℝ, 0 ≤ t → b ≤ m.mabuchi (φ t))
    (σ : ℕ → G) (reg : UniformGeometry q (Model.late (gauged σ φ) (3/2))) :
    ∃ y, IsCscK m q y ∧ ∃ s : ℝ, 0 < s ∧ TailRate err φ y s := by
  let := a.topology
  let := a.countable
  have inside : Model.late (gauged σ φ) (3/2) ⊆ regular m := by
    rintro _ ⟨j, t, h, _, rfl⟩
    refine ⟨_, _, t, pull (σ j) φ sol, ?_, rfl⟩
    rw [interior_Ici, mem_Ioi]
    linarith [Nat.cast_nonneg (α := ℝ) j]
  obtain ⟨τ, time, hd⟩ := sample law nn sol lower
  let u (j : ℕ) := σ j • φ (τ j)
  have hu (j) : u j ∈ Model.late (gauged σ φ) (3/2) :=
    ⟨j, τ j, (time j).1, (time j).2, rfl⟩
  have zero : Tendsto (q.diss ∘ u) atTop (𝓝 0) := by
    refine hd.congr' (Eventually.of_forall fun j => ?_)
    have pos : 0 < τ j := by linarith [(time j).1, Nat.cast_nonneg (α := ℝ) j]
    exact (dissipation_pull (q := q) law sol (σ j) (pull _ _ sol) (inv _) pos).symm
  obtain ⟨l, hl, κ, _, conv⟩ := a.limits.cluster inside reg u hu zero
  obtain ⟨ref⟩ := a.references l hl
  obtain ⟨ε, he, basin⟩ := ref.tail c (drop_of_dissipation law nn) pull bounded a.limits a.compare
  have small := (ref.continuous.continuousAt.tendsto.comp conv).eventually
    (gt_mem_nhds (ref.center.trans_lt he))
  obtain ⟨i, hi⟩ := small.exists
  let j := κ i
  have hs : 0 < τ j := by linarith [(time j).1, Nat.cast_nonneg (α := ℝ) j]
  obtain ⟨y, hy, rate⟩ := basin _ (translate_global c sol hs.le) (σ j) (by
    rw [zero_add]
    exact hi.le)
  exact ⟨y, hy, τ j + 2*ref.τ, add_pos hs (mul_pos (by norm_num) ref.time), rate.unshift⟩

end PCF.Flow.ParabolicTheory
