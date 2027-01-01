module

public import PCF.Equation.Model
public import PCF.Properness.Properness
import Mathlib.Tactic.Linarith

/-! # Normalized windows and uniform density bounds, Tian–Zheng, Proposition 6.7 -/

@[expose] public section
namespace PCF.Flow
open Set

variable {H X : Type*} [PseudoMetricSpace H] {m : Model H X}

/-- H uses d₁, and base corresponds to the zero potential. The geometric
comparison in change is (6.29)–(6.30) at order q, after taking logs. -/
structure Gauge (G : Type*) [Group G] [MulAction G H] (m : Model H X) (base : H) (q : ℝ := 2) : Prop where
  isom : ∀ g : G, ∀ x y : H, dist (g • x) (g • y) = dist x y
  pull : ∀ g : G, ∀ φ, m.Solution φ (Ici 0) → m.Solution (fun t => g • φ t) (Ici 0)
  invariant : (∃ b, ∀ x, b ≤ m.mabuchi x) → ∀ g : G, ∀ x,
    m.mabuchi (g • x) = m.mabuchi x
  /-- (6.11)–(6.12) and nonnegative entropy. -/
  control : ∀ D A : ℝ, ∃ B : ℝ, ∀ h, dist base h ≤ D → m.mabuchi h ≤ A → m.S h ≤ B
  distance : ∀ B : ℝ, ∃ D : ℝ, ∀ h, m.S h ≤ B → dist base h ≤ D
  change : ∀ D : ℝ, ∃ K : ℝ, ∀ g : G, dist base (g • base) ≤ D →
    dist base (g⁻¹ • base) ≤ D → ∀ h, m.logIAt q (g • h) ≤ K + m.logIAt q h

variable {G : Type*} [Group G] [MulAction G H] {base : H} {φ : ℝ → H}

/-- Keep a single automorphism throughout each length-two window. -/
def gauged (σ : ℕ → G) (φ : ℝ → H) (j : ℕ) (t : ℝ) : H := σ j • φ t

/-- Proposition 6.7 for a fixed choice of gauges. Their displacement
bound is independent of the moment order. The comparison K at a change
of gauges and the resulting moment bound may depend on that order. -/
theorem Gauge.window_moments {q : ℝ} (a : Gauge G m base q)
    (p : ProperModulo G base m.mabuchi) (sol : m.Solution φ (Ici 0))
    (hd : AntitoneOn (fun t => m.mabuchi (φ t)) (Ici 0))
    (R : ℝ) (σ : ℕ → G) (hσ : ∀ j : ℕ, dist base (σ j • φ j) ≤ R)
    (e : MomentEstimates m q) :
    ∃ B : ℝ, 0 < B ∧
      ∀ j : ℕ, ∀ t ∈ Icc (j : ℝ) (j + 2 : ℝ), m.momentAt q (gauged σ φ j t) ≤ B := by
  let ψ := gauged σ φ
  have hψ (j) : m.Solution (ψ j) (Ici 0) := a.pull (σ j) φ sol
  obtain ⟨b, hb⟩ := a.control R (m.mabuchi (φ 0))
  have start (j : ℕ) : m.S (ψ j j) ≤ b := by
    refine hb _ (hσ j) ?_
    rw [show ψ j j = σ j • φ j from rfl, a.invariant p.lower]
    exact hd self_mem_Ici (Nat.cast_nonneg j) (Nat.cast_nonneg j)
  let B := e.C * Real.exp (e.C * 2) * (1 + b)
  have sub (j : ℕ) (t : ℝ) : Icc (j : ℝ) t ⊆ Ici 0 :=
    fun _ hr => (Nat.cast_nonneg j).trans hr.1
  have hs (j : ℕ) (t : ℝ) (hl : (j : ℝ) ≤ t) (hu : t ≤ (j : ℝ) + 2) :
      m.S (ψ j t) ≤ B :=
    e.growth_bound (hψ j) hl (sub j t) (by linarith) (start j)
  obtain ⟨D, hD⟩ := a.distance B
  obtain ⟨K, hK⟩ := a.change (R + D)
  have jump (j : ℕ) : m.logIAt q (ψ (j+1) ((j : ℝ)+1)) ≤
      K + m.logIAt q (ψ j ((j : ℝ)+1)) := by
    let g := σ (j+1) * (σ j)⁻¹
    have hg : dist base (g • base) ≤ R + D := by
      refine (transition_displacement a.isom base (φ ((j : ℝ)+1)) _ _).trans
        (add_le_add ?_ (hD _ (hs j _ (by linarith) (by linarith))))
      simpa only [Nat.cast_succ] using hσ (j+1)
    have hi := (inverse_displacement a.isom base g).le.trans hg
    simpa only [g, ψ, gauged, mul_smul, inv_smul_smul] using hK g hg hi (ψ j ((j : ℝ)+1))
  obtain ⟨C, hC⟩ := e.decay B
  obtain ⟨U, hU⟩ := logMoment_window_bound (fun j t => m.logIAt q (ψ j t))
    (C := C) m.positive (fun j t hl hu => hC _ _ (hψ j) _ t hl (sub j t)
      (fun r hr => hs j r hr.1 (hr.2.trans hu))) jump
  refine ⟨Real.exp (q * m.A * (B + e.C)) * Real.exp U,
    mul_pos (Real.exp_pos _) (Real.exp_pos _), ?_⟩
  exact fun j t ht => e.moment_bound (hs j t ht.1 ht.2) (hU j t ht.1 ht.2)

/-- Choose the gauges once, then use the second moment for the waiting-time estimate. -/
theorem Gauge.windows (a : Gauge G m base) (e : Estimates m)
    (p : ProperModulo G base m.mabuchi) (sol : m.Solution φ (Ici 0))
    (hd : AntitoneOn (fun t => m.mabuchi (φ t)) (Ici 0)) :
    ∃ σ : ℕ → G, σ 0 = 1 ∧ ∃ B : ℝ, 0 < B ∧
      ∀ j : ℕ, ∀ t ∈ Icc (j : ℝ) (j + 2 : ℝ), m.moment (gauged σ φ j t) ≤ B := by
  obtain ⟨R, σ, h0, hσ⟩ := p.gauges_of_antitoneOn φ hd
  exact ⟨σ, h0, a.window_moments p sol hd R σ hσ e.toMomentEstimates⟩

/-- Proposition 3.2 with L = 2, δ = 1 gives one bound across all j. -/
theorem Gauge.late_density (a : Gauge G m base) (e : Estimates m)
    (p : ProperModulo G base m.mabuchi) (sol : m.Solution φ (Ici 0))
    (hd : AntitoneOn (fun t => m.mabuchi (φ t)) (Ici 0)) :
    ∃ σ : ℕ → G, m.FBound (Model.late (gauged σ φ) 1) := by
  obtain ⟨σ, _, B, hB, hm⟩ := a.windows e p sol hd
  obtain ⟨K, hK⟩ := e.waiting B 2 1 hB zero_lt_one (by norm_num)
  refine ⟨σ, max 0 K, le_max_left _ _, ?_⟩
  rintro _ ⟨j, t, h1, h2, rfl⟩ x
  have sub : Icc (j : ℝ) (j+2 : ℝ) ⊆ Ici 0 :=
    fun _ hr => (Nat.cast_nonneg j).trans hr.1
  exact (hK _ _ (a.pull (σ j) φ sol) _ sub (hm j) t ⟨h1, h2.le⟩ x).trans (le_max_right _ _)

end PCF.Flow
