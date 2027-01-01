module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith

/-! # Two exponential integrability inputs on a fixed Kähler background

These propositions state the forms used in Tian–Zheng, Lemma 6.4. The
predicate psh specifies the background form. A geometric implementation
must supply it, the averages and the Monge–Ampère energy of exponent one.
Only continuous potentials are needed for this application.
-/

@[expose] public section
noncomputable section
namespace Kahler
open Set

variable {X : Type*} [TopologicalSpace X]

/-- Common normalization for the potential and for either envelope. -/
theorem sup_normalization [CompactSpace X] [Nonempty X] {u : X → ℝ} (hu : Continuous u) :
    ∃ s, IsGreatest (range fun x => u x - s) 0 := by
  obtain ⟨p, _, mx⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hu.continuousOn
  refine ⟨u p, ⟨p, sub_self _⟩, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact sub_nonpos.mpr (mx (mem_univ x))

/-- The α-invariant estimate, as cited from Di Nezza–Guedj–Lu [21],
proof of Theorem 2.1, and Zeriahi [52]. The supremum of z is zero. -/
def AlphaInvariant (μ : (X → ℝ) → ℝ) (psh : (X → ℝ) → Prop) : Prop :=
  ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ z, psh z → Continuous z →
    IsGreatest (range z) 0 → μ (fun x => Real.exp (-ε * z x)) ≤ C

/-- Application form of Di Nezza–Guedj–Lu [21], Corollary 2.2.
Here ν integrates against θ̂ⁿ and E u = ∫ (−u)(θ̂+ddᶜu)ⁿ. The reference
volume is one and the normalized potential has supremum −1. -/
def MoserTrudinger (ν : (X → ℝ) → ℝ) (psh : (X → ℝ) → Prop)
    (E : (X → ℝ) → ℝ) : Prop :=
  ν (fun _ => 1) = 1 → ∀ k : ℕ, 0 < k → ∀ L : ℝ, 0 < L →
    ∃ K : ℝ, ∀ u, psh u → Continuous u → IsGreatest (range u) (-1) →
      E u ≤ L → ν (fun x => Real.exp (-(k : ℝ) * u x)) ≤ K

/-- For V = ∫ θⁿ the scaled form θ̂ = cθ has volume one. -/
def volumeScale (n : ℕ) (V : ℝ) : ℝ := V ^ (-(n : ℝ)⁻¹)

theorem volumeScale_pos (n : ℕ) {V : ℝ} (hV : 0 < V) : 0 < volumeScale n V :=
  Real.rpow_pos_of_pos hV _

theorem volumeScale_unit {n : ℕ} {V : ℝ} (hn : 0 < n) (hV : 0 < V) :
    volumeScale n V ^ n * V = 1 := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  unfold volumeScale
  rw [← Real.rpow_mul_natCast hV.le, neg_mul, inv_mul_cancel₀ hn', Real.rpow_neg_one,
    inv_mul_cancel₀ hV.ne']

def scaledPotential (c : ℝ) (z : X → ℝ) : X → ℝ := fun x => c*z x - 1

omit [TopologicalSpace X] in
theorem scaledPotential_max {c : ℝ} {z : X → ℝ} (hc : 0 < c)
    (hz : IsGreatest (range z) 0) : IsGreatest (range (scaledPotential c z)) (-1) := by
  obtain ⟨x, hx⟩ := hz.1
  refine ⟨⟨x, by simp [scaledPotential, hx]⟩, ?_⟩
  rintro _ ⟨y, rfl⟩
  unfold scaledPotential
  linarith only [mul_nonpos_of_nonneg_of_nonpos hc.le (hz.2 (mem_range_self y))]

/-- Transfer an integer-exponent estimate for u = cz − 1 to a real
exponent p on z. The same integer k > p/c works for the whole family. -/
theorem MoserTrudinger.transfer {μ ν E : (X → ℝ) → ℝ} {psh : (X → ℝ) → Prop}
    (mt : MoserTrudinger ν psh E) (unit : ν (fun _ => 1) = 1)
    {c p D : ℝ} (hc : 0 < c) (hp : 0 < p) (hD : 0 ≤ D)
    (compare : ∀ f g, Continuous f → Continuous g → (∀ x, 0 ≤ f x) →
      (∀ x, f x ≤ g x) → μ f ≤ D * ν g) (L : ℝ) :
    ∃ K : ℝ, ∀ z, Continuous z → IsGreatest (range z) 0 →
      psh (scaledPotential c z) → E (scaledPotential c z) ≤ L →
      μ (fun x => Real.exp (-p * z x)) ≤ K := by
  obtain ⟨k, hk⟩ := exists_nat_gt (p/c)
  have hk' := (div_pos hp hc).trans hk
  obtain ⟨K, hK⟩ := mt unit k (by exact_mod_cast hk') (max 1 L)
    (zero_lt_one.trans_le (le_max_left _ _))
  refine ⟨D*K, fun z hz hm hpsh he => ?_⟩
  have hu : Continuous (scaledPotential c z) := (continuous_const.mul hz).sub continuous_const
  refine le_trans (compare _ _ (continuous_const.mul hz).rexp (continuous_const.mul hu).rexp
    (fun _ => (Real.exp_pos _).le) ?_) (mul_le_mul_of_nonneg_left
      (hK _ hpsh hu (scaledPotential_max hc hm) (he.trans (le_max_right _ _))) hD)
  intro x
  rw [Real.exp_le_exp]
  change -p * z x ≤ -(k : ℝ) * (c * z x - 1)
  linarith only [hk', mul_le_mul_of_nonpos_right ((div_lt_iff₀ hc).mp hk).le
    (hm.2 (mem_range_self x))]

end Kahler
