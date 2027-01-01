module

public import Kahler.Parabolic.SecantEllipticity
public import Kahler.Parabolic.SpatialDifferenceQuotient
public import Kahler.CoverSegment
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! # The spatial difference-quotient equation in a fixed chart

Chen–Zheng §5.6, (5.35) and (5.36). We use the pressure **term** in
the velocity, so p = −P in (5.1). This agrees with the sign of the
pressure in the Cheng–Tian modules. Any spatially constant velocity
normalization cancels separately at each time. No derivative of the
pressure in time is required.
-/
@[expose] public section
noncomputable section
namespace PCF.ParabolicTheory
open Kahler MatrixCalculus ComplexHessian Matrix Set
open PotentialChart (complexify)
open Spatial (quotient)
open scoped ComplexOrder Matrix.Norms.Operator

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (X Y : ι → E) {v x : E} {ρ : ℝ} {f : E → ℝ}

def hess (f : E → ℝ) := gram X Y (complexify f)

theorem hess_shift (f : E → ℝ) (a x : E) :
    hess X Y (fun z => f (z + a)) x = hess X Y f (x + a) := by
  have e (j : ι) : dbar (X j) (Y j) (complexify fun z => f (z + a)) =
      fun z => dbar (X j) (Y j) (complexify f) (z + a) := by
    funext z
    change dbar _ _ (fun y => complexify f (y + a)) z = _
    simp only [dbar, fderiv_comp_add_right]
  ext i j : 1
  change metric X Y _ i j x = metric X Y _ i j (x+a)
  rw [metric, e, metric, dz, dz, fderiv_comp_add_right]

theorem hess_quotient (hx : ContDiffAt ℝ 2 f x)
    (hy : ContDiffAt ℝ 2 f (x + ρ • v)) :
    hess X Y (quotient f v ρ) x = ρ⁻¹ • (hess X Y f (x + ρ • v) - hess X Y f x) := by
  have ht : ContDiffAt ℝ 2 (fun z => f (z + ρ • v)) x :=
    hy.comp x (contDiffAt_id.add contDiffAt_const)
  rw [← hess_shift X Y f, smul_sub]
  have e : quotient f v ρ = fun z => ρ⁻¹ * f (z + ρ • v) + -ρ⁻¹ * f z := by
    funext z
    rw [quotient, mul_sub, neg_mul, sub_eq_add_neg]
  rw [e, hess, hess, hess, gram_real_linear X Y _ _ (contDiff_ofReal ht) (contDiff_ofReal hx),
    neg_smul, sub_eq_add_neg]

variable [Fintype ι] [DecidableEq ι]

def principal (A : Matrix ι ι ℂ) (f : E → ℝ) (x : E) :=
  (A * hess X Y f x).trace.re

/-- The data are only required at the two chart points in question.
The source p already includes the sign from the velocity equation. -/
structure Velocity (b : E → ℝ) (φ : ℝ → E → ℝ) (p : E → ℝ)
    (g : E → Matrix ι ι ℂ) (c t : ℝ) (x : E) : Prop where
  base : ContDiffAt ℝ 2 b x
  potential : ContDiffAt ℝ 2 (φ t) x
  positive : (g x).PosDef
  metric : g x = hess X Y b x + hess X Y (φ t) x
  time : HasDerivAt (fun s => φ s x)
    (Real.log (g x).det.re - Real.log (hess X Y b x).det.re + p x + c) t

variable {X Y} {b : E → ℝ} {φ : ℝ → E → ℝ} {p : E → ℝ}
  {g : E → Matrix ι ι ℂ} {t c : ℝ}

def coefficient (g : E → Matrix ι ι ℂ) (v : E) (ρ : ℝ) (x : E) :=
  meanInverse (g x) (g (x + ρ • v))

def source (X Y : ι → E) (b p : E → ℝ) (g : E → Matrix ι ι ℂ)
    (v : E) (ρ : ℝ) (x : E) :=
  principal X Y (coefficient g v ρ x) (quotient b v ρ) x -
  quotient (fun y => Real.log (hess X Y b y).det.re) v ρ x + quotient p v ρ x

namespace Velocity

variable (hx : Velocity X Y b φ p g c t x) (hy : Velocity X Y b φ p g c t (x + ρ • v))

include hx hy

theorem density :
    quotient (fun z => Real.log (g z).det.re) v ρ x =
      principal X Y (coefficient g v ρ x) (quotient (φ t) v ρ) x +
      principal X Y (coefficient g v ρ x) (quotient b v ρ) x := by
  rw [quotient, log_det_secant_real hx.positive hy.positive, principal, principal,
    hess_quotient X Y hx.potential hy.potential, hess_quotient X Y hx.base hy.base]
  have e : g (x + ρ • v) - g x =
      (hess X Y (φ t) (x + ρ • v) - hess X Y (φ t) x) +
      (hess X Y b (x + ρ • v) - hess X Y b x) := by
    rw [hy.metric, hx.metric]
    abel
  rw [e, mul_add, trace_add, Complex.add_re, mul_add]
  simp only [coefficient, Matrix.mul_smul, trace_smul, Complex.smul_re, smul_eq_mul]

/-- (5.35), with the exact pressure quotient instead of a pointwise
mean-value representation whose evaluation point could vary with x. -/
theorem secant :
    HasDerivAt (fun s => quotient (φ s) v ρ x)
      (principal X Y (coefficient g v ρ x) (quotient (φ t) v ρ) x +
        source X Y b p g v ρ x) t := by
  have d := (hy.time.sub hx.time).const_mul ρ⁻¹
  unfold source
  rw [← add_assoc, ← add_sub_assoc, ← hx.density hy]
  convert d using 1
  · rfl
  simp only [quotient]
  ring

/-- (5.36). Freezing at a different coefficient only introduces
one principal part with the coefficient difference. -/
theorem frozen (D : Matrix ι ι ℂ) :
    HasDerivAt (fun s => quotient (φ s) v ρ x)
      (principal X Y D (quotient (φ t) v ρ) x +
        principal X Y (coefficient g v ρ x - D) (quotient (φ t) v ρ) x +
        source X Y b p g v ρ x) t := by
  rw [principal, principal, sub_mul, trace_sub, Complex.sub_re, add_sub_cancel]
  exact hx.secant hy

end Velocity
end PCF.ParabolicTheory
