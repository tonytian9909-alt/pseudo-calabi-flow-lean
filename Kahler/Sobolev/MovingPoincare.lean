module

public import Kahler.Moment
public import Kahler.Density
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Spatial inequalities for a family of moving probability measures

External inputs in the application form of Tian–Zheng, arXiv:2610.34340v1,
Lemma 3.3, (3.15), citing Guo–Phong–Song–Sturm and Guedj–Tô. We record
only the estimates used there. No equivalence to the original geometric
theorems is asserted. In particular a geometric instance must justify the
uniform constants and applicability to the chosen class of test functions.
-/

@[expose] public section
noncomputable section
namespace Kahler
open MeasureTheory

variable {X H : Type*} [TopologicalSpace X] [MeasurableSpace X] {ν : Measure X}

/-- A slice with density exp F over the fixed probability volume ν.
The domain selects actual energy-space representatives. In the Kähler
application grad is the length of the moving gradient in the convention
of the Dirichlet form. Its values outside the domain are immaterial. -/
structure MovingSlice (ν : Measure X) where
  F : X → ℝ
  continuous : Continuous F
  normalized : (∫ x, Real.exp (F x) ∂ν) = 1
  domain : Set (X → ℝ)
  grad : (X → ℝ) → X → ℝ

namespace MovingSlice
variable (a : MovingSlice ν)

def volume : Measure X := ν.withDensity fun x => ENNReal.ofReal (Real.exp (a.F x))

theorem integrable_exp : Integrable (fun x => Real.exp (a.F x)) ν :=
  Integrable.of_integral_ne_zero (a.normalized.symm ▸ one_ne_zero)

instance probability : IsProbabilityMeasure a.volume where
  measure_univ := by
    rw [volume, withDensity_apply _ .univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal a.integrable_exp
        (ae_of_all _ fun _ => (Real.exp_pos _).le),
      a.normalized, ENNReal.ofReal_one]

theorem integral_volume [OpensMeasurableSpace X] (g : X → ℝ) :
    (∫ x, g x ∂a.volume) = ∫ x, Real.exp (a.F x) * g x ∂ν :=
  integral_exp_density a.continuous g

/-- Only continuous representatives in the specified domain with finite
energy are tested. Smoothness of all continuous functions is unnecessary. -/
def Admissible (v : X → ℝ) : Prop :=
  v ∈ a.domain ∧ Continuous v ∧ Integrable (fun x => (a.grad v x)^2) a.volume

def energy (v : X → ℝ) : ℝ := ∫ x, (a.grad v x)^2 ∂a.volume

def Poincare (C : ℝ) : Prop :=
  ∀ v, a.Admissible v →
    (∫ x, (v x - ∫ y, v y ∂a.volume)^2 ∂a.volume) ≤ C * a.energy v

/-- The moving-mean-zero specialization used for the pressure in
Cheng–Tian, arXiv:2603.19405v1, (3.12). -/
theorem Poincare.centered {a : MovingSlice ν} {C : ℝ} (h : a.Poincare C)
    {v : X → ℝ} (hv : a.Admissible v) (hz : (∫ x, v x ∂a.volume) = 0) :
    (∫ x, (v x)^2 ∂a.volume) ≤ C * a.energy v := by
  simpa only [hz, sub_zero] using h v hv

/-- Squared L²χ estimate, including the lower-order term in (3.15). -/
def Sobolev (χ C : ℝ) : Prop :=
  ∀ v, a.Admissible v →
    (moment a.volume (2*χ) (fun x => |v x|)) ^ χ⁻¹ ≤
      C * (a.energy v + ∫ x, (v x)^2 ∂a.volume)

def densityMoment (p : ℝ) : ℝ := ∫ x, Real.exp (p * a.F x) ∂ν

/-- Normalization saves one factor of exp B in the second moment.
Only the upper bound on the log density enters. -/
theorem densityMoment_two_le {B : ℝ} (h : ∀ x, a.F x ≤ B) :
    a.densityMoment 2 ≤ Real.exp B := by
  have hm := a.integrable_exp.aestronglyMeasurable
  have hi := a.integrable_exp.const_mul (Real.exp B)
  have cmp (x : X) : Real.exp (a.F x) * Real.exp (a.F x) ≤ Real.exp B * Real.exp (a.F x) :=
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (h x)) (Real.exp_pos _).le
  have hj := hi.mono_nonneg (hm.mul hm)
    (ae_of_all _ fun x => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (ae_of_all _ cmp)
  have bound := integral_mono hj hi cmp
  rw [integral_const_mul, a.normalized, mul_one] at bound
  simpa only [densityMoment, two_mul, Real.exp_add, Pi.mul_apply] using bound

end MovingSlice

/-- The first inequality of (3.15). One constant works on every slice
meeting the same one-sided density moment bound. -/
def UniformMovingPoincare [IsProbabilityMeasure ν] (a : H → MovingSlice ν) : Prop :=
  ∀ p B : ℝ, 1 < p → 0 < B → ∃ C : ℝ, 0 ≤ C ∧
    ∀ h, (a h).densityMoment p ≤ B → (a h).Poincare C

/-- The second inequality of (3.15) is a separate optional input.
The exponent is also fixed before the choice of slice. -/
def UniformMovingSobolev [IsProbabilityMeasure ν] (n : ℕ) (a : H → MovingSlice ν) : Prop :=
  0 < n ∧ ∀ p B : ℝ, 1 < p → 0 < B → ∃ χ C : ℝ, 1 < χ ∧ 0 ≤ C ∧
    (if n = 1 then χ = 2 else χ < (n : ℝ) / (n - 1 : ℝ)) ∧
    ∀ h, (a h).densityMoment p ≤ B → (a h).Sobolev χ C

theorem UniformMovingPoincare.bounded [IsProbabilityMeasure ν] {a : H → MovingSlice ν}
    (h : UniformMovingPoincare a) (B : ℝ) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ i, (∀ x, (a i).F x ≤ B) → (a i).Poincare P := by
  obtain ⟨P, hp, bound⟩ := h 2 (Real.exp B) (by norm_num) (Real.exp_pos _)
  exact ⟨P, hp, fun i hi => bound i ((a i).densityMoment_two_le hi)⟩

variable [IsProbabilityMeasure ν] [CompactSpace X] [OpensMeasurableSpace X]
  {v : X → ℝ} {C l : ℝ}

/-- Exact change of second moment under a constant shift. -/
theorem shifted_square (hv : Continuous v) (b : ℝ) :
    (∫ x, (v x - b)^2 ∂ν) =
      (∫ x, (v x)^2 ∂ν) - 2*b*(∫ x, v x ∂ν) + b^2 := by
  have hi : Integrable v ν :=
    hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (fun x => v x ^ 2) ν :=
    (hv.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hk := hi.const_mul (2*b)
  have hl : Integrable (fun x => v x ^ 2 - 2*b*v x) ν := hj.sub hk
  have e : (fun x => (v x - b)^2) = fun x => (v x ^ 2 - 2*b*v x) + b^2 := by
    funext x
    ring
  rw [e, integral_add hl (integrable_const _), integral_sub hj hk, integral_const_mul]
  simp

/-- A background-mean-zero function minimizes the squared distance to
constants at zero, even when the comparison constant is a moving mean. -/
theorem centered_square (hv : Continuous v) (hz : (∫ x, v x ∂ν) = 0) (b : ℝ) :
    (∫ x, (v x - b)^2 ∂ν) = (∫ x, (v x)^2 ∂ν) + b^2 := by
  rw [shifted_square hv, hz, mul_zero, sub_zero]

/-- A lower density bound transfers the moving Poincaré inequality to
the background norm. The loss in the squared estimate is exactly 1/λ₀. -/
theorem MovingSlice.Poincare.background {a : MovingSlice ν} (h : a.Poincare C)
    (hl : 0 < l) (lower : ∀ x, l ≤ Real.exp (a.F x))
    (hv : a.Admissible v) (hz : (∫ x, v x ∂ν) = 0) :
    (∫ x, (v x)^2 ∂ν) ≤ C / l * a.energy v := by
  let b := ∫ y, v y ∂a.volume
  have hc : Continuous (fun x => (v x - b)^2) := (hv.2.1.sub continuous_const).pow 2
  have hi : Integrable (fun x => (v x - b)^2) ν :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (fun x => Real.exp (a.F x) * (v x - b)^2) ν :=
    (a.continuous.rexp.mul hc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have cmp := integral_mono (hi.const_mul l) hj
    (fun x => mul_le_mul_of_nonneg_right (lower x) (sq_nonneg _))
  rw [integral_const_mul, centered_square hv.2.1 hz, ← a.integral_volume] at cmp
  rw [div_mul_eq_mul_div, le_div_iff₀' hl]
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg b)) hl.le).trans
    (cmp.trans (h v hv))

/-- Under |F| ≤ B the choice p = 2 gives a uniform moment and
λ₀ = exp(−B). The resulting constant precedes the slice and the test. -/
theorem UniformMovingPoincare.background {a : H → MovingSlice ν}
    (h : UniformMovingPoincare a) (B : ℝ) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ i, (∀ x, |(a i).F x| ≤ B) →
      ∀ v, (a i).Admissible v → (∫ x, v x ∂ν) = 0 →
        (∫ x, (v x)^2 ∂ν) ≤ P * (a i).energy v := by
  obtain ⟨C, hc, bound⟩ := h.bounded B
  refine ⟨C / Real.exp (-B), div_nonneg hc (Real.exp_pos _).le, ?_⟩
  intro i hi v hv hz
  exact (bound i (fun x => (abs_le.mp (hi x)).2)).background (Real.exp_pos (-B))
    (fun x => Real.exp_le_exp.mpr (abs_le.mp (hi x)).1) hv hz

end Kahler
