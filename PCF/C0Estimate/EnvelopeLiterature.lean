module

public import Kahler.ExponentialIntegrability
public import PCF.Dissipation.Energy
import Mathlib.Tactic.Linarith

/-! # Applying exponential integrability to the envelopes in Lemma 6.4

The two cited estimates are separate Prop parameters. Identifying the
normalized potentials, measures and energies is geometric work. In
particular neither contact-set mass nor (6.24) is a literature input here.
-/

@[expose] public section
noncomputable section
namespace PCF.Flow
open Kahler Set

variable {H X : Type*} [TopologicalSpace X] {m : Model H X} {b q : ℝ}
variable {z : Bool → H → X → ℝ} {energy : H → ℝ}

/-- θ± = Aω₀ ± Ric(ω₀), z± = w± − sup w±. The sign true denotes +.
For V = ∫ θ₊ⁿ, c = V^(−1/n), use θ̂ = cθ₊ and u = cz₊ − 1.
Here ν integrates against θ̂ⁿ, E is its energy of exponent one and
energy h is the unscaled ∫ (−z₊)(θ₊ + ddᶜz₊)ⁿ before (6.24). -/
structure EnvelopeNormalization (m : Model H X) (z : Bool → H → X → ℝ) (energy : H → ℝ) where
  psh : Bool → (X → ℝ) → Prop
  admissible : ∀ i h, psh i (z i h)
  maximum : ∀ i h, IsGreatest (range (z i h)) 0
  V : ℝ
  positive : 0 < V
  ν : (X → ℝ) → ℝ
  scaledPsh : (X → ℝ) → Prop
  E : (X → ℝ) → ℝ
  scaled : ∀ h, scaledPsh (scaledPotential (volumeScale m.n V) (z true h))
  volume : ν (fun _ => 1) = volumeScale m.n V ^ m.n * V
  comparison : ∃ D : ℝ, 0 ≤ D ∧ ∀ f, Continuous f → (∀ x, 0 ≤ f x) → m.mean f ≤ D * ν f
  scaleEnergy : ∀ h, E (scaledPotential (volumeScale m.n V) (z true h)) =
    1 + volumeScale m.n V ^ (m.n+1) * energy h

namespace EnvelopeNormalization

private theorem mono (a : MomentData m b q) {f g : X → ℝ} (hf : Continuous f)
    (hg : Continuous g) (hle : ∀ x, f x ≤ g x) : m.mean f ≤ m.mean g := by
  simpa only [one_mul, zero_mul, add_zero] using a.meanComparison _ _ _ 1 0 1 hf hf hg
    (fun x => by simpa only [one_mul, zero_mul, add_zero] using hle x)

variable (r : EnvelopeNormalization m z energy) (a : MomentData m b q)
variable (cont : ∀ i h, Continuous (z i h))
include a cont

/-- The two backgrounds may give different α-invariant exponents.
The smaller exponent works for both signs since z± ≤ 0. -/
theorem alpha (ha : ∀ i, AlphaInvariant m.mean (r.psh i)) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ i h,
      m.mean (fun x => Real.exp (-ε * z i h x)) ≤ C := by
  choose ε C he hc hα using ha
  let e := min (ε true) (ε false)
  refine ⟨e, max (C true) (C false), lt_min (he _) (he _),
    (hc true).trans_le (le_max_left _ _), ?_⟩
  intro i h
  have hi : e ≤ ε i := by
    cases i
    exacts [min_le_right _ _, min_le_left _ _]
  have hC : C i ≤ max (C true) (C false) := by
    cases i
    exacts [le_max_right _ _, le_max_left _ _]
  refine le_trans ?_ ((hα i _ (r.admissible i h) (cont i h) (r.maximum i h)).trans hC)
  refine mono a (continuous_const.mul (cont i h)).rexp (continuous_const.mul (cont i h)).rexp ?_
  intro x
  rw [Real.exp_le_exp]
  exact mul_le_mul_of_nonpos_right (neg_le_neg hi) ((r.maximum i h).2 (mem_range_self x))

/-- The exponent is arbitrary. The energy scaling is applied after
choosing a single integer for the entire energy sublevel. -/
theorem trudinger (mt : MoserTrudinger r.ν r.scaledPsh r.E)
    (p : ℝ) (hp : 0 < p) (L : ℝ) :
    ∃ K : ℝ, ∀ h, energy h ≤ L → m.mean (fun x => Real.exp (-p * z true h x)) ≤ K := by
  have hunit := r.volume.trans (volumeScale_unit m.dimPos r.positive)
  have hc := volumeScale_pos m.n r.positive
  obtain ⟨D, hD, hcmp⟩ := r.comparison
  obtain ⟨K, hK⟩ := mt.transfer (μ := m.mean) hunit hc hp hD
    (fun f g hf hg hn h => (mono a hf hg h).trans
      (hcmp g hg fun x => (hn x).trans (h x)))
    (1 + volumeScale m.n r.V ^ (m.n+1) * L)
  refine ⟨K, fun h he => hK _ (cont true h) (r.maximum true h) (r.scaled h) ?_⟩
  rw [r.scaleEnergy]
  exact add_le_add_right (mul_le_mul_of_nonneg_left he (pow_nonneg hc.le _)) _

end EnvelopeNormalization
end PCF.Flow
