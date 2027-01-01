module

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed
public import Mathlib.Order.Filter.AtTopBot.Archimedean
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose

/-!
# Properness and a choice of automorphisms

Tian–Zheng, arXiv:2612.44063v1, Definition 6.1 and the first step of
Proposition 6.7. The intended space is the normalized potentials with d₁.
The selection step only uses an action. Isometry (6.7) enters in (6.28).
-/

@[expose] public section

namespace PCF.Estimates

open Filter

variable (G : Type*) [Group G] {X : Type*} [PseudoMetricSpace X] [MulAction G X]

/-- Distance from the reference potential to the orbit, allowing a nonclosed orbit. -/
noncomputable def orbitDist (base x : X) : ℝ := ⨅ g : G, dist base (g • x)

/-- Sequential properness modulo automorphisms, including the lower energy bound. -/
structure ProperModulo (base : X) (M : X → ℝ) : Prop where
  lower : ∃ b : ℝ, ∀ x, b ≤ M x
  proper : ∀ φ : ℕ → X, Tendsto (fun j => orbitDist G base (φ j)) atTop atTop →
    Tendsto (fun j => M (φ j)) atTop atTop

theorem orbitDist_nonneg (base x : X) : 0 ≤ orbitDist G base x :=
  le_ciInf fun _ => dist_nonneg

theorem orbitDist_le (base x : X) (g : G) : orbitDist G base x ≤ dist base (g • x) := by
  refine ciInf_le ⟨0, ?_⟩ g
  rintro _ ⟨_, rfl⟩
  exact dist_nonneg

/-- The distance infimum can be approximated, with no minimizer assumption. -/
theorem exists_approx_gauge (base x : X) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : G, dist base (g • x) < orbitDist G base x + ε := by
  unfold orbitDist
  exact exists_lt_of_ciInf_lt (lt_add_of_pos_right _ hε)

variable {G} {base : X} {M : X → ℝ}

/-- Energy sublevels have bounded orbit distance. No linear lower bound is required. -/
theorem ProperModulo.sublevel_bound (hp : ProperModulo G base M) (A : ℝ) :
    ∃ C : ℝ, ∀ x, M x ≤ A → orbitDist G base x ≤ C := by
  by_contra! h
  choose φ hM hdist using fun j : ℕ => h (j : ℝ)
  have hdiv := hp.proper φ
    (tendsto_atTop_mono (fun j => (hdist j).le) tendsto_natCast_atTop_atTop)
  obtain ⟨j, hj⟩ := (hdiv.eventually_gt_atTop A).exists
  exact (not_lt_of_ge (hM j)) hj

/-- Select one automorphism at each integer time using an error of at most one. -/
theorem ProperModulo.exists_gauges (hp : ProperModulo G base M) (φ : ℕ → X)
    {A : ℝ} (hM : ∀ j, M (φ j) ≤ A) :
    ∃ C : ℝ, ∃ σ : ℕ → G, ∀ j, dist base (σ j • φ j) ≤ C := by
  obtain ⟨C, hC⟩ := hp.sublevel_bound A
  choose σ hσ using fun j => exists_approx_gauge G base (φ j) zero_lt_one
  exact ⟨C + 1, σ, fun j =>
    (hσ j).le.trans (add_le_add_left (hC _ (hM j)) 1)⟩

/-- The initial choice can be fixed to the identity by enlarging the bound once. -/
theorem ProperModulo.exists_gauges_one (hp : ProperModulo G base M) (φ : ℕ → X)
    {A : ℝ} (hM : ∀ j, M (φ j) ≤ A) :
    ∃ C : ℝ, ∃ σ : ℕ → G, σ 0 = 1 ∧ ∀ j, dist base (σ j • φ j) ≤ C := by
  obtain ⟨C, σ, hσ⟩ := hp.exists_gauges φ hM
  refine ⟨max (dist base (φ 0)) C, (fun j => if j = 0 then 1 else σ j), rfl, ?_⟩
  rintro (_ | j)
  · change dist base ((1 : G) • φ 0) ≤ _
    rw [one_smul]
    exact le_max_left _ _
  · exact (hσ (j + 1)).trans (le_max_right _ _)

/-- Apply the choice to an energy-decreasing trajectory at integer times. -/
theorem ProperModulo.gauges_of_antitoneOn (hp : ProperModulo G base M) (φ : ℝ → X)
    (hM : AntitoneOn (fun t => M (φ t)) (Set.Ici 0)) :
    ∃ C : ℝ, ∃ σ : ℕ → G, σ 0 = 1 ∧ ∀ j, dist base (σ j • φ j) ≤ C := by
  apply hp.exists_gauges_one (fun j => φ j) (A := M (φ 0))
  exact fun j => hM Set.self_mem_Ici (Nat.cast_nonneg j) (Nat.cast_nonneg j)

/-- Equation (6.28). Evaluate both representatives at the same overlap time. -/
theorem transition_displacement
    (isom : ∀ g : G, ∀ x y : X, dist (g • x) (g • y) = dist x y)
    (base x : X) (σ τ : G) :
    dist base ((τ * σ⁻¹) • base) ≤ dist base (τ • x) + dist base (σ • x) := by
  have h := isom (τ * σ⁻¹) base (σ • x)
  rw [mul_smul τ σ⁻¹ (σ • x), inv_smul_smul] at h
  exact (dist_triangle_right base ((τ * σ⁻¹) • base) (τ • x)).trans_eq
    (congrArg (dist base (τ • x) + ·) h)

/-- A displacement bound in (6.28) also controls the inverse automorphism. -/
theorem inverse_displacement
    (isom : ∀ g : G, ∀ x y : X, dist (g • x) (g • y) = dist x y)
    (base : X) (g : G) : dist base (g⁻¹ • base) = dist base (g • base) := by
  rw [← isom g base (g⁻¹ • base), smul_inv_smul, dist_comm]

end PCF.Estimates
