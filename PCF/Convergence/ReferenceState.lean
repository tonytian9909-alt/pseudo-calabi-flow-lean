module

public import PCF.Convergence.DecayTransport
public import PCF.Stability.SequentialGap
import Mathlib.Tactic.Linarith

/-! # An equilibrium neighborhood of an arbitrary cscK state

Entering a Chen–Zheng neighbourhood at an arbitrary cscK state.

The solution already exists globally. The hypotheses collected here are
local controls on a single finite window and the spatial and variational
inputs on a common compact set. The initial change of gauge is composed
with all later gauges, so the derivative and the recovery estimate can be
taken throughout in the original coordinates.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow.ParabolicTheory
open Set PCF.ParabolicTheory.Stability

variable {G H X V Z : Type*} [Group G] [MulAction G H]
  {m : Model H X} {q : Observables H X} {err : Errors H} {φ : ℝ → H} {l : H}

/-- The distance uses one fixed Banach norm at the reference l.
The map u can give coordinates in a smaller Hölder exponent. -/
def distanceAt {E : Type*} [NormedAddCommGroup E] (u : H → E) (l h : H) : ℝ :=
  ‖u h - u l‖

@[simp] theorem distanceAt_self {E : Type*} [NormedAddCommGroup E] (u : H → E) (l : H) :
    distanceAt u l l = 0 := by simp [distanceAt]

/-- The norm of the initial datum need not be measured at the global
background potential. Only the Mabuchi functional is shifted. -/
def relativeEnergy (m : Model H X) (l h : H) := m.mabuchi h - m.mabuchi l

variable [TopologicalSpace H]

/-- Inputs on the local chart at one reference. Typically size is
distanceAt, finite is Equilibrium.control and K contains the smoothed
states of all the local windows. The clock τ can depend on l. -/
structure Reference (G V Z : Type*) [Group G] [MulAction G H]
    (m : Model H X) (q : Observables H X) (l : H) where
  size : H → ℝ
  center : size l = 0
  τ : ℝ
  time : 0 < τ
  finite : FiniteControl m size τ
  R : ℝ
  radius : 0 < R
  K : Set H
  inside : interiorStates m {h | size h < R} τ ⊆ K
  defect : H → ℝ
  basin : Basin G (relativeEnergy m l) size defect K
  rayleigh : Rayleigh (K × V) Z
  spectrum : rayleigh.Sequential
  tests : ∀ ψ, m.Solution ψ (Ici 0) → ∀ σ : ℝ → G, (∀ t, τ ≤ t → σ t • ψ t ∈ K) →
    Nonempty (DirichletData rayleigh (q.diss ∘ ψ) τ (fun t => defect (σ t • ψ t)))
  interpolation : ∃ A : ℝ, 0 < A ∧ ∀ h, ∀ g : G, g • h ∈ K →
    ∀ x, |speed m h x|^4 ≤ A * q.diss h
  recovery : Recovery G m q K

namespace Reference
variable (a : Reference G V Z m q l)
include a

theorem continuous : Continuous a.size := by
  simpa only [one_smul] using a.basin.action 1

/-- The local finite-time estimate gives each restart, with no assumption
on how the representative at the next restart is chosen. -/
theorem restart (c : ContinuationEstimates.Cauchy m.criterionEquation)
    (drop : EnergyDrop m)
    (pull : ∀ g : G, ∀ ψ, m.Solution ψ (Ici 0) → m.Solution (fun t => g • ψ t) (Ici 0)) :
    ∃ r : ℝ, 0 < r ∧ ∀ ψ, m.Solution ψ (Ici 0) →
      Restart G a.size (relativeEnergy m l) a.K r a.R a.τ ψ (Ici 0) := by
  obtain ⟨r, hr, h⟩ := a.finite a.R a.radius
  refine ⟨r, hr, ?_⟩
  intro ψ sol s hs g small
  let u (t : ℝ) := g • ψ (t+s)
  have tr : m.Solution u (Ico 0 (2*a.τ)) :=
    solution_restrict c (translate_global c (pull g ψ sol) hs) (fun _ ht => ht.1)
  have bound := h u tr (by simpa [u] using small.le)
  have ht := a.time
  have at_time (t) (th : t ∈ Ico s (s + 2*a.τ)) : a.size (g • ψ t) < a.R := by
    simpa only [u, sub_add_cancel] using bound (t-s) ⟨sub_nonneg.mpr th.1, by linarith [th.2]⟩
  change 0 ≤ s at hs
  have sub : Ico s (s+2*a.τ) ⊆ Ici 0 := fun _ h => hs.trans h.1
  refine ⟨sub, sub_le_sub_right (drop ψ none sol hs (add_nonneg hs ht.le)
    (le_add_of_nonneg_right ht.le)) _, at_time, ?_⟩
  intro t th
  exact a.inside ⟨_, _, s, t, pull g ψ sol, th, sub, at_time, rfl⟩

/-- Quantify the permitted error before extracting a time from a
convergent subsequence. The first pullback g is fixed for this restart. -/
theorem gauges (c : ContinuationEstimates.Cauchy m.criterionEquation)
    (drop : EnergyDrop m)
    (pull : ∀ g : G, ∀ ψ, m.Solution ψ (Ici 0) → m.Solution (fun t => g • ψ t) (Ici 0))
    {d : ℝ} (hd : 0 < d) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ψ, m.Solution ψ (Ici 0) → ∀ g : G, a.size (g • ψ 0) ≤ ε →
      ∃ σ : ℝ → G, ∀ t, a.τ ≤ t → σ t • ψ t ∈ a.K ∧ a.defect (σ t • ψ t) ≤ d := by
  obtain ⟨r, hr, restart⟩ := a.restart c drop pull
  obtain ⟨ε, he, apply⟩ := a.basin.stable hr a.time hd a.R
  refine ⟨ε, he, fun ψ sol g near => ?_⟩
  let u (t : ℝ) := g • ψ t
  have su : m.Solution u (Ici 0) := pull g ψ sol
  have dec : AntitoneOn (relativeEnergy m l ∘ u) (Ici 0) :=
    fun _ hx _ hy le => sub_le_sub_right (drop u none su hx hy le) _
  obtain ⟨_, cover⟩ := apply u _ self_mem_Ici near dec (restart u su)
  have h (t : ℝ) : ∃ b : G, a.τ ≤ t → b • ψ t ∈ a.K ∧ a.defect (b • ψ t) ≤ d := by
    by_cases late : a.τ ≤ t
    · obtain ⟨b, _, inside⟩ := cover t (a.time.le.trans late)
      exact ⟨b*g, fun ht => by simpa only [mul_smul] using inside ht⟩
    · exact ⟨1, fun ht => (late ht).elim⟩
  choose σ hσ using h
  exact ⟨σ, hσ⟩

/-- Local convergence for a translated global solution. No bound for
high derivatives at the restarting instant is needed. -/
theorem tail [FirstCountableTopology H] (c : ContinuationEstimates.Cauchy m.criterionEquation)
    (drop : EnergyDrop m)
    (pull : ∀ g : G, ∀ ψ, m.Solution ψ (Ici 0) → m.Solution (fun t => g • ψ t) (Ici 0))
    (bounded : ∀ h, ∃ B, ∀ x, |m.potential h x| ≤ B)
    (limits : Limits m q err) (cmp : Comparison m q err) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ψ, m.Solution ψ (Ici 0) → ∀ g : G, a.size (g • ψ 0) ≤ ε →
      ∃ y, IsCscK m q y ∧ TailRate err ψ y (2*a.τ) := by
  have spec := a.spectrum
  obtain ⟨d, hd, gap⟩ := spec.gap
  obtain ⟨ε, he, find⟩ := a.gauges c drop pull hd
  refine ⟨ε, he, fun ψ sol g near => ?_⟩
  obtain ⟨σ, hσ⟩ := find ψ sol g near
  obtain ⟨test⟩ := a.tests ψ sol σ (fun t ht => (hσ t ht).1)
  have nn (t) (ht : a.τ ≤ t) : 0 ≤ (q.diss ∘ ψ) t :=
    (test.energy t ht) ▸ (spec.nonneg _).1
  have damp := test.damped nn gap (fun t ht => (hσ t ht).2)
  obtain ⟨A, ha, eval⟩ := a.interpolation
  let B := max 1 (A * q.diss (ψ a.τ))
  have hB : 1 ≤ B := le_max_left _ _
  have init : q.diss (ψ a.τ) ≤ B^4/A := by
    apply (le_div_iff₀' ha).mpr
    exact (le_max_right _ _).trans (le_self_pow₀ hB (by decide))
  have sp := speed_of_fourth a.time hd (one_pos.trans_le hB) sol damp ha init
    (fun t ht => eval _ (σ t) (hσ t ht).1)
  obtain ⟨y, hy, _, rate, _⟩ :=
    convergence_of_speed a.recovery limits cmp a.time sol
      (fun t ht => ⟨σ t, (hσ t ht).1⟩) (bounded _) sp (damp.tendsto hd nn)
  exact ⟨y, hy, rate⟩

end Reference
end PCF.Flow.ParabolicTheory
