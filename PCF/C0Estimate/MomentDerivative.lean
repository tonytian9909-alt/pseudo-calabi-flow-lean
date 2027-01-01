module

public import PCF.Equation.Model
public import PCF.C0Estimate.Entropy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The weighted moment estimate for every real p > 1

Tian–Zheng, arXiv:2612.44063v1, §6.2. The coefficient A is fixed
before choosing p or the energy sublevel. Geometry supplies the
first variation and the sign of the weighted Laplacian. The pressure
bound is used only in the last step of (6.25).
-/

@[expose] public section
noncomputable section
namespace PCF.Flow
open Set

variable {H X : Type*}

namespace Model
variable (m : Model H X)

def weightedMean (p : ℝ) (h : H) (f : X → ℝ) : ℝ :=
  m.mean (fun x => m.weightDensity p h x * f x) / m.weightedAt p h

/-- Left-hand side of (6.19) at exponent p. -/
def pressureMoment (p : ℝ) (h : H) : ℝ :=
  m.mean (fun x => Real.exp (-p * (m.P h x + m.A * m.potential h x)))

/-- The formula Δv = ΔF + ΔP from (6.1)–(6.2). -/
def lapV (ΔF : H → X → ℝ) (h : H) (x : X) : ℝ :=
  ΔF h x + m.Rbar - m.ric h x

/-- ΔGₚ = ΔF − λₚ Δφ with Δφ = n − tr_ω ω₀. -/
def lapG (p : ℝ) (ΔF : H → X → ℝ) (h : H) (x : X) : ℝ :=
  ΔF h x - momentSlope m.A p * (m.n - m.trace h x)

def logMomentRate (p : ℝ) (ΔF : H → X → ℝ) (h : H) : ℝ :=
  p * m.weightedMean p h (m.lapV ΔF h) -
    p * m.A * m.weightedMean p h (fun x => m.F h x + m.P h x) +
    p * m.A * m.entropy h

end Model

variable [TopologicalSpace X] {m : Model H X} {C p : ℝ}

/-- Geometric input at exponent p. The order and linearity rule for the mean
is restricted to continuous integrands on the compact background. The
constant C is the one in the upper bound on the normalized potential. -/
structure MomentGeometry (m : Model H X) (C : ℝ) (p : ℝ := 2) where
  order : 1 < p
  lapF : H → X → ℝ
  contF : ∀ h, Continuous (m.F h)
  contP : ∀ h, Continuous (m.P h)
  contPotential : ∀ h, Continuous (m.potential h)
  contLapV : ∀ h, Continuous (m.lapV lapF h)
  contLapG : ∀ h, Continuous (m.lapG p lapF h)
  sameMass : ∀ h, m.mean (fun x => Real.exp (m.F h x)) = m.mean (fun _ => 1)
  jNonneg : ∀ h, 0 ≤ m.mean (m.potential h)
  supPotential : ∀ h x, m.potential h x ≤ m.mean (m.potential h) + C
  ricciLower : ∀ h x, -m.A * m.trace h x ≤ m.ric h x
  /-- Integration by parts against exp((p−1)Gₚ) ωⁿ / Iₚ gives minus a squared norm. -/
  byParts : ∀ h, m.weightedMean p h (m.lapG p lapF h) ≤ 0
  firstVariation : ∀ φ I, m.Solution φ I → ∀ s t, Icc s t ⊆ I →
    ContinuousOn (m.logIAt p ∘ φ) (Icc s t) ∧ ∀ r ∈ Ioo s t,
      HasDerivAt (m.logIAt p ∘ φ) (m.logMomentRate p lapF (φ r)) r

/-- The compact Borel probability space case is proved in Volume. -/
structure MomentData (m : Model H X) (C : ℝ) (p : ℝ := 2) extends MomentGeometry m C p where
  meanComparison : PCF.Estimates.MeanComparison m.mean Continuous
  weightPos : ∀ h, 0 < m.weightedAt p h

/-- Add Lemma 6.4 to the first-variation data. -/
structure MomentInputs (m : Model H X) (C : ℝ) (p : ℝ := 2) extends MomentData m C p where
  pressure : ∀ B : ℝ, ∃ L : ℝ, ∀ h, m.S h ≤ B → m.pressureMoment p h ≤ L

theorem MomentGeometry.weight_continuous (a : MomentGeometry m C p) (h : H) : Continuous (m.weightDensity p h) :=
  (continuous_const.mul
    ((a.contF h).sub (continuous_const.mul (a.contPotential h)))).rexp

namespace MomentData
variable (a : MomentData m C p)
include a

/-- The entropy sign uses only the tangent inequality for exp and equal masses. -/
theorem entropy_nonneg (h : H) : 0 ≤ m.entropy h :=
  PCF.Estimates.entropy_nonneg a.meanComparison (F := m.F h) (a.contF h).rexp
    continuous_const ((a.contF h).rexp.mul (a.contF h)) (a.sameMass h).ge

theorem lower (h : H) : 0 ≤ m.S h :=
  add_nonneg (a.jNonneg h) (a.entropy_nonneg h)

end MomentData

namespace MomentInputs
variable (a : MomentInputs m C p)
include a

/-- The weight costs at most exp(pA sup φ), so the bound on J controls
the loss when passing from (6.14) to (6.13). -/
theorem unweight : ∀ h, m.momentAt p h ≤ Real.exp (p * m.A * (m.S h + C)) * m.weightedAt p h := by
  intro h
  have hineq := a.meanComparison (fun x => Real.exp (p * m.F h x)) (fun _ => 1)
    (m.weightDensity p h) 1 0 (Real.exp (p * m.A * (m.S h + C)))
    (continuous_const.mul (a.contF h)).rexp continuous_const (a.weight_continuous h) (by
      intro x
      rw [one_mul, zero_mul, add_zero, Model.weightDensity, momentExponent, ← Real.exp_add, Real.exp_le_exp]
      have hs : m.potential h x ≤ m.S h + C := by
        unfold Model.S
        linarith only [a.supPotential h x, a.entropy_nonneg h]
      linarith only [mul_le_mul_of_nonneg_left hs
        (mul_nonneg (zero_le_one.trans a.order.le) m.positive.le)])
  rw [one_mul, zero_mul, add_zero] at hineq
  exact hineq

/-- Ric(ω₀) ≥ −Aω₀ implies that the trace of Ric(ω₀) + λₚω₀ is nonnegative.
The ΔGₚ term is then eliminated by integration by parts. -/
theorem lapV_mean_le (h : H) :
    m.weightedMean p h (m.lapV a.lapF h) ≤ m.Rbar + momentSlope m.A p * m.n := by
  have hw := a.weight_continuous h
  have hcmp := a.meanComparison
    (fun x => m.weightDensity p h x * m.lapV a.lapF h x)
    (fun x => m.weightDensity p h x * m.lapG p a.lapF h x)
    (m.weightDensity p h) 1 (-1) (m.Rbar + momentSlope m.A p * m.n)
    (hw.mul (a.contLapV h)) (hw.mul (a.contLapG h)) hw (by
      intro x
      have ht : 0 ≤ m.trace h x :=
        (mul_nonneg (Nat.cast_nonneg m.n) (Real.exp_pos _).le).trans (m.traceLower h x)
      have hv : m.lapV a.lapF h x - m.lapG p a.lapF h x ≤ m.Rbar + momentSlope m.A p * m.n := by
        unfold Model.lapV Model.lapG
        linarith only [a.ricciLower h x,
          mul_le_mul_of_nonneg_right (momentSlope_gt m.positive a.order).le ht]
      have hpos : 0 ≤ m.weightDensity p h x := (Real.exp_pos _).le
      linarith only [mul_le_mul_of_nonneg_left hv hpos])
  have ibp := a.byParts h
  unfold Model.weightedMean at ibp ⊢
  rw [div_le_iff₀ (a.weightPos h)] at ibp ⊢
  rw [show m.mean (m.weightDensity p h) = m.weightedAt p h from rfl] at hcmp
  linarith only [ibp, hcmp]

/-- Jensen for the single tilted expectation used on p. 73. Apply the
tangent inequality to −p(F+P) at its weighted mean. Multiplication by
the weight cancels F, leaving precisely the pressure moment in (6.19). -/
theorem jensen (h : H) {L : ℝ} (hL : m.pressureMoment p h ≤ L) :
    -p * m.weightedMean p h (fun x => m.F h x + m.P h x) ≤ Real.log L - m.logIAt p h := by
  let v := fun x => m.F h x + m.P h x
  have hv : Continuous v := (a.contF h).add (a.contP h)
  have hw := a.weight_continuous h
  have cancel : (fun x => m.weightDensity p h x * Real.exp (-p * v x)) =
      (fun x => Real.exp (-p * (m.P h x + m.A * m.potential h x))) := by
    funext x
    unfold Model.weightDensity momentExponent v
    rw [← Real.exp_add]
    congr 1
    ring
  exact PCF.Estimates.weighted_jensen a.meanComparison (v := v) (θ := -p) hw
    (hw.mul hv) (hw.mul (continuous_const.mul hv).rexp)
    (fun _ => (Real.exp_pos _).le) (a.weightPos h) (L := L) (by rw [cancel]; exact hL)

/-- Pointwise upper bound for the logarithmic derivative in (6.25). -/
theorem rate_le (h : H) {B L : ℝ} (hb : m.S h ≤ B) (hL : m.pressureMoment p h ≤ L) :
    m.logMomentRate p a.lapF h ≤
      p * (m.Rbar + momentSlope m.A p * m.n) + p * m.A * B + m.A * Real.log L - m.A * m.logIAt p h := by
  have he : m.entropy h ≤ B := by
    unfold Model.S at hb
    linarith only [a.jNonneg h, hb]
  unfold Model.logMomentRate
  have hp : 0 ≤ p := zero_le_one.trans a.order.le
  linarith only [mul_le_mul_of_nonneg_left (a.lapV_mean_le h) hp,
    mul_le_mul_of_nonneg_left he (mul_nonneg hp m.positive.le),
    mul_le_mul_of_nonneg_left (a.jensen h hL) m.positive.le]

/-- (6.25), with a constant chosen uniformly before the solution and times.
This supplies the `differential` field of `Estimates`. -/
theorem differential : ∀ B : ℝ, ∃ K : ℝ, ∀ φ I, m.Solution φ I →
    ∀ s t, Icc s t ⊆ I → (∀ r ∈ Icc s t, m.S (φ r) ≤ B) →
      ContinuousOn (m.logIAt p ∘ φ) (Icc s t) ∧ ∀ r ∈ Ioo s t,
        ∃ d, HasDerivAt (m.logIAt p ∘ φ) d r ∧ d ≤ K - m.A * m.logIAt p (φ r) := by
  intro B
  obtain ⟨L, hL⟩ := a.pressure B
  refine ⟨p * (m.Rbar + momentSlope m.A p * m.n) + p * m.A * B + m.A * Real.log L, ?_⟩
  intro φ I hφ s t hI hb
  obtain ⟨hc, hd⟩ := a.firstVariation φ I hφ s t hI
  refine ⟨hc, ?_⟩
  intro r hr
  have he := hb r (Ioo_subset_Icc_self hr)
  exact ⟨_, hd r hr, a.rate_le _ he (hL _ he)⟩

end MomentInputs
end PCF.Flow
