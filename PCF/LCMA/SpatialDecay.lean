module

public import PCF.LCMA.Neighborhoods
public import PCF.LCMA.BallComparison
public import Kahler.InteriorOscillation
import Mathlib.Tactic.Linarith

/-! # From positive supersolutions and heat gains to oscillation decay

The ball radius A is fixed before invoking Lemma 4.4. Only then do
we use the heat gains for the larger radius 8R. All comparisons apply
uniformly to the whole density class and to every approximation time.
-/
@[expose] public section
namespace PCF.LCMA
open Kahler ComplexCover MeasureTheory

variable {ι κ X H : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X]
  {a : ComplexCover ι κ X} {b : a.Potential} {d : Family H X} {p : H → b.SameClass}

/-- The scale in the source bound is the resolvent time. -/
theorem Approx.source {t E : ℝ} {u v : X → ℝ} {g : b.SameClass}
    (app : Approx g t u v) (ht : 0 < t) (err : ∀ x, |u x - v x| ≤ E) (x : X) :
    |Real.exp (b.ratio g.val x) * g.val.laplacian v x| ≤ t⁻¹ * E := by
  apply (le_inv_mul_iff₀ ht).mpr
  have h := err x
  rw [abs_sub_comm, ← app x, sub_sub_cancel, abs_mul, abs_of_pos ht] at h
  exact h

variable [MeasurableSpace X] {μ : Measure X}

/-- The density hypothesis for classical tests, using the same
Laplacian and the same background probability as the approximation. -/
def LocalDensity (d : Family H X) (p : H → b.SameClass) (μ : Measure X)
    (B : ℝ) (δ : H → ℝ → X → X → ℝ) : Prop :=
  ∀ A : ℝ, 1 ≤ A → ∃ R c T : ℝ, A < R ∧ 0 < c ∧ 0 < T ∧
    ∀ h, (∀ x, |d.F h x| ≤ B) → ∀ r, 0 < r → r ≤ T → ∀ z,
      (p h).val.DensityToPoint μ (fun x => Real.exp (b.ratio (p h).val x))
        {y | δ h r z y < 8*R} {y | δ h r z y < R} {y | δ h r z y < A} r c

/-- The background comparison from (2.24e) is needed only at radius 1.
The factor in the smaller background ball can absorb a strict inequality. -/
def BackgroundBalls (d : Family H X) (B : ℝ) (δ : H → ℝ → X → X → ℝ) : Prop :=
  ∃ l k : ℝ, 0 < l ∧ 0 < k ∧ ∀ h, (∀ x, |d.F h x| ≤ B) →
    ∀ r, 0 < r → r ≤ 1 → ∀ x y, dist x y ≤ l * r ^ k → δ h r x y < 1

variable [Nonempty X] [IsFiniteMeasure μ]

/-- The implication from (4.10) and (5.6) to (5.8). -/
theorem spatial_decay {B A : ℝ} {δ : H → ℝ → X → X → ℝ}
    (background : BackgroundBalls d B δ)
    (loc : LocalDensity d p μ B δ) (hA : 1 ≤ A)
    (gain : ∀ L : ℝ, 1 ≤ L → ∃ T g C : ℝ, 0 < T ∧ 0 < g ∧ 0 ≤ C ∧
      ∀ h, (∀ x, |d.F h x| ≤ B) → HeatGain (δ h) A L T g C) :
    ∃ s : ScaleParameters, ∀ h, (∀ x, |d.F h x| ≤ B) → ∀ t, 0 < t → t ≤ 1 →
      ∀ u v, a.Twice u → a.Twice v → Approx (p h) t u v → Decay s t u v := by
  obtain ⟨l,k,hl,hk,close⟩ := background
  obtain ⟨R,c,T,hR,hc,hT,lower⟩ := loc A hA
  obtain ⟨S,g,C,hS,hg,hC,heat⟩ := gain (8*R) (by linarith)
  obtain ⟨q,hq,hq₁,nest⟩ := comparison (X := X) hg hC
  let r₀ := min 1 (min T S)
  let s : ScaleParameters := {
    a := q, θ := 1 - min c 1, C := 1, r₀ := r₀, b := l, κ := k, P := 0,
    a_pos := hq, a_lt := hq₁, θ_nn := sub_nonneg.mpr (min_le_right _ _),
    θ_lt := sub_lt_self _ (lt_min hc zero_lt_one), C_nn := zero_le_one,
    r_pos := lt_min zero_lt_one (lt_min hT hS), r_le := min_le_left _ _,
    b_pos := hl, κ_pos := hk, P_nn := le_rfl }
  refine ⟨s,?_⟩
  intro h hf t ht _ u v _ hv app
  apply decay_of_neighborhoods s (fun r z => {y | δ h r z y < A})
    (fun r z => {y | δ h r z y < 8*R})
  · exact fun r hr hi x y le => (close h hf r hr (hi.trans s.r_le) x y le).trans_le hA
  · intro r hr hi z y hy
    exact nest _ _ _ _ (heat h hf) r hr
      (hi.trans ((min_le_right _ _).trans (min_le_right _ _))) (q*r) (mul_pos hq hr) le_rfl z y hy
  · intro E he err r hr hi z O outer x hx y hy
    have test := lower h hf r hr (hi.trans ((min_le_right _ _).trans (min_le_left _ _))) z
    have r8 : R < 8*R := by linarith
    have lim := test.oscillation hr (fun _ h => lt_trans h r8)
      (fun _ h => lt_trans h (hR.trans r8)) hv (mul_nonneg (inv_pos.mpr ht).le he)
      (app.source ht err) outer x hx y hy
    have ho : 0 ≤ O := (abs_nonneg _).trans
      (outer x (lt_trans hx (hR.trans r8)) x (lt_trans hx (hR.trans r8)))
    change _ ≤ (1 - min c 1) * O + 1 * r * (t⁻¹ * E)
    rw [one_mul]
    exact lim.trans (add_le_add (mul_le_mul_of_nonneg_right
      (sub_le_sub_left (min_le_left _ _) _) ho) le_rfl)

end PCF.LCMA
