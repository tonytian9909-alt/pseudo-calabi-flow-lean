module

public import PCF.Continuation.LongTime
public import PCF.Stability.Stability
import Mathlib.Tactic.Linarith

/-! # Conditional assembly of Theorems 6.5 and 6.6 in the original coordinates -/

@[expose] public section
namespace PCF.Flow
open Set Filter
open scoped Topology

variable {H X : Type*} {m : Model H X} {q : Observables H X}
variable {G : Type*} [Group G] [MulAction G H] {err : Errors H}

/-- The pullback invariances used after (6.31). -/
structure Covariant (G : Type*) [Group G] [MulAction G H]
    (m : Model H X) (q : Observables H X) : Prop where
  diss : ∀ g : G, ∀ h, q.diss (g • h) = q.diss h
  cscK : ∀ g : G, ∀ h, IsCscK m q h → IsCscK m q (g • h)

variable {φ : ℝ → H}

/-- Final step from (6.31). Properness can be replaced by any method of
finding regular pulled-back windows and a lower bound along this path.
No convergence of the automorphisms is needed. -/
theorem convergence_of_regular_windows
    (law : EnergyLaw m q) (cov : Covariant G m q)
    (compact : Compactness m q) (stab : Stability m q err)
    (sol : m.Solution φ (Ici 0)) (rates : RateInputs G err φ)
    (lower : ∃ b, ∀ t ∈ Ici (0 : ℝ), b ≤ m.mabuchi (φ t))
    (σ : ℕ → G) (hψ : ∀ j, m.Solution (gauged σ φ j) (Ici 0))
    (hreg : UniformGeometry q (Model.late (gauged σ φ) (3/2))) :
    ∃ y, IsCscK m q y ∧ Exponential err φ y := by
  have hc := law.continuous φ sol
  have hd := law.derivative φ sol
  have hn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ q.diss (φ t) := fun t _ => law.nonneg _
  obtain ⟨τ, ht, hlim⟩ := dissipation_times (m.mabuchi ∘ φ) (q.diss ∘ φ)
    hc hd hn lower
  let u (j : ℕ) := gauged σ φ j (τ j)
  have hu : ∀ j, u j ∈ Model.late (gauged σ φ) (3/2) :=
    fun j => ⟨j, τ j, (ht j).1, (ht j).2, rfl⟩
  have hdu : Tendsto (fun j => q.diss (u j)) atTop (𝓝 0) := by
    simpa only [u, gauged, cov.diss, Function.comp_apply] using hlim
  obtain ⟨l, hl, hnear⟩ := compact.cluster law hreg u hu hdu
  obtain ⟨ε, hε, hbasin⟩ := stab l hl
  obtain ⟨j, hj⟩ := hnear ε hε
  have hs : 0 ≤ τ j := by linarith [(ht j).1, Nat.cast_nonneg (α := ℝ) j]
  obtain ⟨y, hy, htail⟩ := hbasin _ (hψ j) (τ j) hs hj
  exact ⟨(σ j)⁻¹ • y, cov.cscK _ _ hy, rates.pullback (σ j) hs htail⟩

variable [PseudoMetricSpace H] [PseudoMetricSpace X] {base : H}

/-- Properness and the shared estimates supply the regular windows. -/
theorem convergence_of_estimates (e : Estimates m) (hr : LCMA.UniformResolvent m.toFamily)
    (a : Gauge G m base) (p : ProperModulo G base m.mabuchi)
    (law : EnergyLaw m q) (cov : Covariant G m q) (ct : Smoothing m q)
    (compact : Compactness m q) (stab : Stability m q err)
    (sol : m.Solution φ (Ici 0)) (rates : RateInputs G err φ) :
    ∃ y, IsCscK m q y ∧ Exponential err φ y := by
  have hc := law.continuous φ sol
  have hd := law.derivative φ sol
  have hn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ q.diss (φ t) := fun t _ => law.nonneg _
  have hE := energy_antitone (m.mabuchi ∘ φ) (q.diss ∘ φ) hc hd hn
  obtain ⟨σ, hb⟩ := a.late_density e p sol hE
  have hψ (j : ℕ) : m.Solution (gauged σ φ j) (Ici 0) := a.pull _ φ sol
  have hreg := ct.late hr.traceEstimate hψ hb
  obtain ⟨b, hlow⟩ := p.lower
  exact convergence_of_regular_windows law cov compact stab sol rates
    ⟨b, fun t _ => hlow (φ t)⟩ σ hψ hreg

/-- Both conclusions for every initial datum under the recorded analytic
inputs. Properness is required only for the last conjunct. -/
theorem global_and_convergence_of_estimates
    (loc : LocalTheory m) (e : Estimates m) (ext : Continuation m)
    (hr : LCMA.UniformResolvent m.toFamily)
    (a : Gauge G m base) (law : EnergyLaw m q) (cov : Covariant G m q)
    (ct : Smoothing m q) (compact : Compactness m q) (stab : Stability m q err)
    (rates : ∀ ψ, m.Solution ψ (Ici 0) → RateInputs G err ψ) (initial : H) :
    ∃ φ : ℝ → H, φ 0 = initial ∧ m.Solution φ (Ici 0) ∧
      (∀ ψ, ψ 0 = initial → m.Solution ψ (Ici 0) → EqOn φ ψ (Ici 0)) ∧
      (ProperModulo G base m.mabuchi → ∃ y, IsCscK m q y ∧ Exponential err φ y) := by
  obtain ⟨φ, hi, sol, hu⟩ := long_time_of_estimates loc e ext hr initial
  exact ⟨φ, hi, sol, hu, fun p =>
    convergence_of_estimates e hr a p law cov ct compact stab sol (rates φ sol)⟩

end PCF.Flow
