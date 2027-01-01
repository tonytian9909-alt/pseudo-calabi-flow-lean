module

public import PCF.C0Estimate.EnvelopeLiterature
import PCF.C0Estimate.Entropy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The pressure moment in Lemma 6.4

For the two normalized envelopes, only z₊ and z₋, their shifts, the
intersection of the contact sets and the energy of z₊ are needed. The
geometric and pluripotential inputs are separated from (6.22)–(6.24).
-/

@[expose] public section
noncomputable section
namespace PCF.Flow
variable {H X : Type*} [TopologicalSpace X] {m : Model H X} {b q : ℝ}

/-- Project-specific data. The sign true denotes +. Contact mass and
the integral of φ over D₊ ∩ D₋ require (6.20)–(6.21). Domination of the
positive envelope energy uses the Monge–Ampère measure bound in (6.20). -/
structure EnvelopePair (m : Model H X) (b : ℝ) where
  z : Bool → H → X → ℝ
  s : Bool → H → ℝ
  cont : ∀ i h, Continuous (z i h)
  plus : ∀ h x, s true h + z true h x ≤ m.A * m.potential h x + m.P h x
  minus : ∀ h x, s false h + z false h x ≤ m.A * m.potential h x - m.P h x
  contact : ∀ h, ∃ mass integral : ℝ, 1/2 ≤ mass ∧
    2 * m.A * integral ≤ mass * (s true h + s false h) ∧
    -integral ≤ m.mean (m.potential h) + b + m.gap h
  energy : H → ℝ
  domination : ∃ D : ℝ, 0 ≤ D ∧ ∀ h,
    energy h ≤ D * m.moving h (fun x => -z true h x)

/-- The normalization follows from the pressure construction on a cover. -/
structure EnvelopeGeometry (m : Model H X) (b : ℝ) extends EnvelopePair m b where
  unit : m.mean (fun _ => 1) = 1
  centered : ∀ h, m.moving h (m.P h) = 0

/-- Exponential integrability on the fixed pair of envelopes. The
positive branch admits every positive real exponent on energy sublevels. -/
structure EnvelopeInputs (m : Model H X) (b : ℝ) extends EnvelopeGeometry m b where
  alpha : ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ i h,
    m.mean (fun x => Real.exp (-ε * z i h x)) ≤ C
  trudinger : ∀ p : ℝ, 0 < p → ∀ L : ℝ, ∃ K : ℝ, ∀ h, energy h ≤ L →
    m.mean (fun x => Real.exp (-p * z true h x)) ≤ K

namespace EnvelopeInputs

/-- Specialize the α-invariant and Moser–Trudinger estimates only after
fixing the geometric envelopes and their normalization. -/
def of_literature (g : EnvelopeGeometry m b) (a : MomentData m b q)
    (r : EnvelopeNormalization m g.z g.energy)
    (alpha : ∀ i, Kahler.AlphaInvariant m.mean (r.psh i))
    (mt : Kahler.MoserTrudinger r.ν r.scaledPsh r.E) : EnvelopeInputs m b :=
  { toEnvelopeGeometry := g
    alpha := r.alpha a g.cont alpha
    trudinger := r.trudinger a g.cont mt }

variable (w : EnvelopeInputs m b) (a : MomentData m b q)
include w a

/-- Entropy duality (6.22) for the moving density and the test function −f. -/
theorem entropy_dual (h : H) (f : X → ℝ) (hf : Continuous f)
    {ε C : ℝ} (hc : 0 < C) (hC : m.mean (fun x => Real.exp (-ε * f x)) ≤ C) :
    ε * m.moving h (fun x => -f x) ≤ m.entropy h + Real.log C := by
  have hρ := (a.contF h).rexp
  exact PCF.Estimates.entropy_dual a.meanComparison (F := m.F h) (f := fun x => -f x)
    (θ := ε) (B := Real.log C) hρ (hρ.mul hf.neg) (hρ.mul (a.contF h))
    (hρ.mul ((continuous_const.mul hf.neg).sub (a.contF h)))
    (continuous_const.mul hf.neg).rexp ((a.sameMass h).trans w.unit) (by
      simpa only [Real.exp_log hc, mul_neg, neg_mul] using hC)

/-- Integrate the negative obstacle against the moving probability measure. -/
theorem minus_bound (h : H) :
    w.s false h ≤ m.moving h (fun x => -w.z false h x) - m.A * m.gap h := by
  let f := fun x => Real.exp (m.F h x) * (w.s false h + w.z false h x)
  have hf : Continuous f := (a.contF h).rexp.mul (continuous_const.add (w.cont false h))
  have h₁ := a.meanComparison (fun x => Real.exp (m.F h x))
    (fun x => Real.exp (m.F h x) * -w.z false h x) f (w.s false h) (-1) 1
    (a.contF h).rexp ((a.contF h).rexp.mul (w.cont false h).neg) hf
    (by intro x; unfold f; exact le_of_eq (by ring))
  rw [(a.sameMass h).trans w.unit] at h₁
  have h₂ := a.meanComparison f (fun x => Real.exp (m.F h x) * m.P h x)
    (fun x => m.potential h x * Real.exp (m.F h x)) 1 1 m.A hf
    ((a.contF h).rexp.mul (a.contP h)) ((a.contPotential h).mul (a.contF h).rexp) (by
      intro x
      unfold f
      linarith only [mul_le_mul_of_nonneg_left (w.minus h x) (Real.exp_pos (m.F h x)).le])
  have hc := w.centered h
  unfold Model.moving at hc
  unfold Model.moving Model.gap
  linarith only [h₁, h₂, hc]

/-- (6.23). Dividing by the contact mass costs at most a factor of two
when the sum is negative. -/
theorem sum_bound (e : EnergyInputs m b) (h : H) :
    -(4 * m.A * (m.mean (m.potential h) + b + m.gap h)) ≤ w.s true h + w.s false h := by
  have hj := a.jNonneg h
  have hp := e.bpos
  have ha := m.positive
  have hgap : 0 ≤ m.gap h := by
    have hn : (0 : ℝ) < m.n := by exact_mod_cast m.dimPos
    exact nonneg_of_mul_nonneg_right (hj.trans (e.compareJ h)) hn
  obtain ⟨mass, I, hm, hi, hlo⟩ := w.contact h
  rcases le_total 0 (w.s true h + w.s false h) with hs | hs
  · exact (neg_nonpos.mpr (by positivity)).trans hs
  linarith only [hi, mul_le_mul_of_nonneg_left hlo ha.le, mul_le_mul_of_nonpos_right hm hs]

/-- The shift bound (6.23) and the energy bound (6.24) are uniform
on the whole sublevel before choosing an exponential moment. -/
theorem shift_energy_bounds (e : EnergyInputs m b) (B : ℝ) :
    ∃ U L : ℝ, ∀ h, m.S h ≤ B → -U ≤ w.s true h ∧ w.energy h ≤ L := by
  obtain ⟨ε, C, hp, hc, hα⟩ := w.alpha
  obtain ⟨D, hd, hD⟩ := w.domination
  let R := (B + Real.log C) / ε
  let U := 4 * m.A * (B + b + m.n * B) + R
  refine ⟨U, D * R, ?_⟩
  intro h hs
  unfold Model.S at hs
  have hj : m.mean (m.potential h) ≤ B := by linarith only [hs, a.entropy_nonneg h]
  have hz (i : Bool) : m.moving h (fun x => -w.z i h x) ≤ R := by
    apply (le_div_iff₀ hp).mpr
    linarith only [w.entropy_dual a h _ (w.cont i h) hc (hα i h), hs, a.jNonneg h]
  have hgap : 0 ≤ m.gap h := by
    have hn : (0 : ℝ) < m.n := by exact_mod_cast m.dimPos
    exact nonneg_of_mul_nonneg_right ((a.jNonneg h).trans (e.compareJ h)) hn
  have hminus : w.s false h ≤ R := by
    linarith only [w.minus_bound a h, hz false, mul_nonneg m.positive.le hgap]
  have htotal := add_le_add (add_le_add_left hj b) ((e.compareGap h).trans
    (mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg _)))
  have hplus : -U ≤ w.s true h := by
    unfold U
    linarith only [w.sum_bound a e h, hminus, mul_le_mul_of_nonneg_left htotal m.positive.le]
  exact ⟨hplus, (hD h).trans (mul_le_mul_of_nonneg_left (hz true) hd)⟩

/-- Lemma 6.4, (6.19). The same coefficient A works for every p > 0. -/
theorem pressure_of_pos (e : EnergyInputs m b) (p : ℝ) (hp : 0 < p) :
    ∀ B : ℝ, ∃ C : ℝ, ∀ h, m.S h ≤ B →
      m.mean (fun x => Real.exp (-p * (m.P h x + m.A * m.potential h x))) ≤ C := by
  intro B
  obtain ⟨U, L, bounds⟩ := w.shift_energy_bounds a e B
  obtain ⟨K, hK⟩ := w.trudinger p hp L
  refine ⟨Real.exp (p * U) * K, ?_⟩
  intro h hs
  obtain ⟨hplus, henergy⟩ := bounds h hs
  have hcmp := a.meanComparison (fun x => Real.exp (-p * (m.P h x + m.A * m.potential h x)))
    (fun _ => 1) (fun x => Real.exp (-p * w.z true h x)) 1 0 (Real.exp (p * U))
    (continuous_const.mul ((a.contP h).add (continuous_const.mul (a.contPotential h)))).rexp
    continuous_const (continuous_const.mul (w.cont true h)).rexp (by
      intro x
      rw [one_mul, zero_mul, add_zero, ← Real.exp_add, Real.exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_left (w.plus h x) hp.le,
        mul_le_mul_of_nonneg_left hplus hp.le])
  rw [one_mul, zero_mul, add_zero] at hcmp
  exact hcmp.trans (mul_le_mul_of_nonneg_left (hK h henergy) (Real.exp_pos _).le)

/-- Use the pressure bound at the same exponent as the tilted measure. -/
theorem pressure (e : EnergyInputs m b) :
    ∀ B : ℝ, ∃ L : ℝ, ∀ h, m.S h ≤ B → m.pressureMoment q h ≤ L :=
  w.pressure_of_pos a e q (zero_lt_one.trans a.order)

def toMomentInputs (e : EnergyInputs m b) : MomentInputs m b q where
  toMomentData := a
  pressure := w.pressure a e

end EnvelopeInputs
end PCF.Flow
