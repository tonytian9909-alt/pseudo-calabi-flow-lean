module

public import Kahler.AnnularIntegral
public import Kahler.RootMoment
public import Kahler.ExponentialTail
public import Kahler.PoleEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # From two centered exponential moments to a bound at the pole

Only a one-sided comparison of the integration measure with the
volume measure enters the annular estimate. The two measures can be
different, e.g. Lebesgue measure in a chart and global probability.
-/
@[expose] public section
namespace Kahler
open MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ ν : Measure X} {d : X → X → ℝ}
  {f w : X → ℝ} {m A C D E M L V I : ℝ} {q : X}

def ExponentialMoment (μ : Measure X) (w f : X → ℝ) (B : ℝ) : Prop :=
  Integrable (fun x => Real.exp (f x) * w x) μ ∧
  (∫ x, Real.exp (f x) * w x ∂μ) ≤ Real.exp B

/-- The two signs of (3.31) must hold for the same center m. -/
structure PeakMoments (μ : Measure X) (w f : X → ℝ) (D m : ℝ) : Prop where
  center : 0 ≤ m
  upper : ExponentialMoment μ w (fun x => D*(f x-m)) (1/2)
  lower : ExponentialMoment μ w (fun x => -D*(f x-m)) (1/2)

theorem PeakMoments.energy (mom : PeakMoments μ w f D m)
    (hw : ∀ x, 0 ≤ w x) (hi : Integrable w μ)
    (hd : 0 < D) (hm : 0 < M) (hv : 0 < V) (hp : 0 < I) (pole : w q = 1/I)
    (mean : V * w q ≤ M * ∫ x in {x | f x < 1}, w x ∂μ) :
    1 + D * m ≤ poleEnergy (D + 3/2 + Real.log M) I V := by
  have mass := mass_le_of_exp_moment (s := {x | f x < 1}) (a := -D*(1-m))
    hw hi mom.lower.1 mom.lower.2 (fun x hx =>
      mul_le_mul_of_nonpos_left (sub_le_sub_right (le_of_lt hx) _) (neg_nonpos.mpr hd.le))
  have cmp := mean.trans (mul_le_mul_of_nonneg_left mass hm.le)
  rw [pole, ← poleEnergy_eq (P := D + 3/2 + Real.log M) hp hv] at cmp
  have rhs : M * Real.exp (1/2 - -D * (1-m)) =
      Real.exp (Real.log M + (1/2 - -D * (1-m))) := by rw [Real.exp_add,Real.exp_log hm]
  rw [rhs,Real.exp_le_exp] at cmp
  linarith only [cmp]

theorem PeakMoments.decay (mom : PeakMoments μ w (d q) D m)
    (hw : ∀ x, 0 ≤ w x) (hi : Integrable w μ)
    (hd : 0 < D) (hm : 0 < M) (hc : 0 ≤ C) (gap : 1 ≤ D-A)
    (gr : DyadicGrowth ν d A C) (hp : 0 < I) (pole : w q = 1/I)
    (center : dyadicVolume ν d 0 q * w q ≤ M * ∫ x in {x | d q x < 1}, w x ∂μ)
    (small : poleEnergy (D + 3/2 + Real.log M) I (dyadicVolume ν d 0 q) ≤ E)
    {y : X} (nn : 0 ≤ d q y) (tri : ∀ x, d q y ≤ d q x + d y x)
    (mean : dyadicVolume ν d 0 y * w y ≤ M * ∫ x in {x | d y x < 1}, w x ∂μ) :
    w y ≤ C * Real.exp (2*(E-1)) * Real.exp (-d q y) * w q := by
  have em := (mom.energy hw hi hd hm (gr.positive _ _) hp pole center).trans small
  have low (x) (hx : x ∈ {x | d y x < 1}) : D*(d q y-1-m) ≤ D*(d q x-m) := by
    apply mul_le_mul_of_nonneg_left _ hd.le
    change d y x < 1 at hx
    linarith only [tri x,hx]
  have mass := mass_le_of_exp_moment hw hi mom.upper.1 mom.upper.2 low
  refine peak_decay_of_mass (gr.positive _ _) (hw y) (hw q) hm hc nn gap
    (gr.centers q y) ?_ (mean.trans (mul_le_mul_of_nonneg_left
      (mass.trans (Real.exp_le_exp.mpr ?_)) hm.le))
  · rw [pole, ← poleEnergy_eq (P := D + 3/2 + Real.log M) hp (gr.positive 0 q)]
    exact Real.exp_le_exp.mpr (sub_le_sub_left small _)
  · linarith only [em]

/-- The coefficient for (3.41) is chosen before the measures, metric,
center, scale and exponent. -/
theorem exists_root_bound (ha : 0 ≤ A) (hd : A < D) (hc : 0 < C) (hl : 0 < L) :
    ∃ K : ℝ, 1 ≤ K ∧
    ∀ (μ ν : Measure X) [IsFiniteMeasure μ] (d : X → X → ℝ),
    DyadicGrowth ν d A C → (∀ s, MeasurableSet s → μ.real s ≤ L * ν.real s) →
    ∀ j q, Measurable (dyadicDistance d j q) → ∀ w m,
      (∀ x, 0 ≤ w x) → Integrable w μ → (∫ x, w x ∂μ) = 1 →
      PeakMoments μ w (dyadicDistance d j q) D m →
      Integrable (fun x => Real.sqrt (w x)) μ ∧
      (∫ x, Real.sqrt (w x) ∂μ)^2 ≤ K * dyadicVolume ν d j q * Real.exp (A*m) := by
  obtain ⟨R,_,ann⟩ := annular_integral ha hd
  let H := (1 + Real.exp (1/2)) * R * L * C
  refine ⟨max 1 H,le_max_left _ _,?_⟩
  intro μ ν _ d gr cmp j q meas w m hw hi one mom
  have pos := gr.positive j q
  have vol (r : ℝ) (hr : 1 ≤ r) :
      μ.real {x | dyadicDistance d j q x < r} ≤
        L * C * dyadicVolume ν d j q * Real.exp (A*r) :=
    (cmp _ (measurableSet_lt meas measurable_const)).trans
      ((mul_le_mul_of_nonneg_left (gr.growth j q r hr) hl.le).trans_eq (by ring))
  have cut := ann μ _ meas m _ mom.center (by positivity) vol
  obtain ⟨rt,bnd⟩ := root_moment (ha.trans_lt hd) meas hw hi one mom.upper.1 mom.upper.2 cut
  refine ⟨rt,bnd.trans ?_⟩
  have ch := mul_le_mul_of_nonneg_right (le_max_right 1 H)
    (mul_pos pos (Real.exp_pos (A*m))).le
  unfold H at *
  linarith only [ch]

end Kahler
