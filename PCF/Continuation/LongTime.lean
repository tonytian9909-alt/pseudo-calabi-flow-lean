module

public import PCF.Equation.Model
import Mathlib.Tactic.Linarith

/-! # Excluding a finite maximal lifetime

Conditional continuation argument for Tian–Zheng, Theorem 6.5. -/

@[expose] public section
namespace PCF.Flow
open Set

variable {H X : Type*} {m : Model H X}

/-- The p = 2 instance of (6.13), on a finite half-open interval. -/
theorem Estimates.finite_moment (e : Estimates m) {φ : ℝ → H} {T : ℝ}
    (sol : m.Solution φ (Ico 0 T)) :
    ∃ B : ℝ, 0 < B ∧ ∀ t ∈ Ico 0 T, m.moment (φ t) ≤ B := by
  obtain ⟨K,hK,bound⟩ := e.finite_bound T (m.S (φ 0)) (m.logI (φ 0))
  refine ⟨K,hK,fun t ht => bound φ _ sol 0 t ht.1 ?_ ?_ le_rfl le_rfl⟩
  · exact fun _ hr => ⟨hr.1,hr.2.trans_lt ht.2⟩
  · exact (sub_zero t).le.trans ht.2.le

/-- Slide [t-T/2,t] up to T, using a fixed waiting time T/4.
Constants are chosen before t. There is no evaluation at the missing endpoint. -/
theorem Estimates.finite_density (e : Estimates m) {φ : ℝ → H} {T : ℝ} (ht : 0 < T)
    (sol : m.Solution φ (Ico 0 T)) (init : m.FBound (φ '' Icc 0 (T/2))) :
    m.FBound (φ '' Ico 0 T) := by
  obtain ⟨B, hB, hm⟩ := e.finite_moment sol
  obtain ⟨K, hK⟩ := e.waiting B (T/2) (T/4) hB (by linarith) (by linarith)
  obtain ⟨D, hD, hd⟩ := init
  refine ⟨max D K, hD.trans (le_max_left _ _), ?_⟩
  rintro _ ⟨t, ⟨ht₀, htT⟩, rfl⟩ x
  rcases le_total t (T/2) with hearly | hlate
  · exact (hd _ ⟨t, ⟨ht₀, hearly⟩, rfl⟩ x).trans (le_max_left _ _)
  have sub : Icc (t - T/2) (t - T/2 + T/2) ⊆ Ico 0 T := by
    rintro r ⟨a, b⟩
    constructor <;> linarith
  exact (hK φ _ sol _ sub (fun r hr => hm r (sub hr)) t
    ⟨by linarith, by linarith⟩ x).trans (le_max_right _ _)

/-- A genuine extension agrees with the given solution throughout its old domain. -/
def ExtendsPast (m : Model H X) (φ : ℝ → H) (T : ℝ) : Prop :=
  ∃ U : ℝ, T < U ∧ ∃ ψ : ℝ → H, m.Solution ψ (Ico 0 U) ∧ EqOn ψ φ (Ico 0 T)

/-- None denotes infinite forward lifetime. -/
def lifetime : Option ℝ → Set ℝ
  | none => Ici 0
  | some T => Ico 0 T

/-- The local Cauchy theory is separate from all a priori estimates.
Maximality only rules out a strictly longer continuation at a finite endpoint. -/
structure LocalTheory (m : Model H X) : Prop where
  maximal : ∀ initial : H, ∃ φ : ℝ → H, ∃ τ : Option ℝ,
    φ 0 = initial ∧ 0 ∈ lifetime τ ∧ m.Solution φ (lifetime τ) ∧
    ∀ T, τ = some T → ¬ExtendsPast m φ T
  unique : ∀ φ ψ, m.Solution φ (Ici 0) → m.Solution ψ (Ici 0) →
    φ 0 = ψ 0 → EqOn φ ψ (Ici 0)

variable [PseudoMetricSpace X]

/-- The part of CT Corollary 4.7 consumed by the flow. -/
def ExtensionCriterion (m : Model H X) : Prop :=
  ∀ φ T, 0 < T → m.Solution φ (Ico 0 T) → m.FBound (φ '' Ico 0 T) →
    CommonModulus m.P (φ '' Ico 0 T) → ExtendsPast m φ T

/-- Compact initial regularity and the analytic continuation input from
Cheng–Tian, Corollary 4.7, transported to the E = 0 normalization. -/
structure Continuation (m : Model H X) : Prop where
  initialBound : ∀ φ T, 0 < T → m.Solution φ (Ico 0 T) → m.FBound (φ '' Icc 0 (T/2))
  extensionCriterion : ExtensionCriterion m

/-- Any argument controlling F can be used here, independently of the
weighted moment method. -/
theorem extends_of_density (ct : ExtensionCriterion m)
    (hr : LCMA.TraceEstimate m.toFamily) {φ : ℝ → H} {T : ℝ}
    (ht : 0 < T) (sol : m.Solution φ (Ico 0 T))
    (hb : m.FBound (φ '' Ico 0 T)) : ExtendsPast m φ T := by
  apply ct φ T ht sol hb
  obtain ⟨B, hB, hf⟩ := hb
  exact m.toPressure.modulus hr hB hf

theorem extends_of_estimates (e : Estimates m) (ct : Continuation m)
    (hr : LCMA.TraceEstimate m.toFamily) {φ : ℝ → H} {T : ℝ}
    (ht : 0 < T) (sol : m.Solution φ (Ico 0 T)) : ExtendsPast m φ T := by
  exact extends_of_density ct.extensionCriterion hr ht sol
    (e.finite_density ht sol (ct.initialBound φ T ht sol))

/-- Short proof of Theorem 6.5 using only (1.6b), an extension criterion
and finite-time density control on top of the local theory. -/
theorem long_time_of_density (loc : LocalTheory m) (ct : ExtensionCriterion m)
    (hr : LCMA.TraceEstimate m.toFamily)
    (bound : ∀ φ T, 0 < T → m.Solution φ (Ico 0 T) → m.FBound (φ '' Ico 0 T))
    (initial : H) :
    ∃ φ : ℝ → H, φ 0 = initial ∧ m.Solution φ (Ici 0) ∧
      ∀ ψ, ψ 0 = initial → m.Solution ψ (Ici 0) → EqOn φ ψ (Ici 0) := by
  obtain ⟨φ, τ, hi, hτ, sol, hmax⟩ := loc.maximal initial
  cases τ with
  | none =>
    exact ⟨φ, hi, sol, fun ψ hψ hsol => loc.unique φ ψ sol hsol (hi.trans hψ.symm)⟩
  | some T =>
    exact False.elim (hmax T rfl (extends_of_density ct hr hτ.2 sol (bound φ T hτ.2 sol)))

/-- Theorem 6.5 reduced to local theory, the cited estimates and LCMA inputs.
Uniqueness is on nonnegative times. The arbitrary values at negative times
are irrelevant. Properness and automorphisms are absent from this theorem. -/
theorem long_time_of_estimates (loc : LocalTheory m) (e : Estimates m)
    (ct : Continuation m) (hr : LCMA.UniformResolvent m.toFamily) (initial : H) :
    ∃ φ : ℝ → H, φ 0 = initial ∧ m.Solution φ (Ici 0) ∧
      ∀ ψ, ψ 0 = initial → m.Solution ψ (Ici 0) → EqOn φ ψ (Ici 0) :=
  long_time_of_density loc ct.extensionCriterion hr.traceEstimate
    (fun φ T ht sol => e.finite_density ht sol (ct.initialBound φ T ht sol)) initial

end PCF.Flow
